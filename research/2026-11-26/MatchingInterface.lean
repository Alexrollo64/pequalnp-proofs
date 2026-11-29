import MatchingDialogue

namespace Alexrollo64.MatchingInterface
open RectangleEncoding MatchingDialogue

/-- Fixed sequence of local operations and single-bit transfers. Each side
keeps unrestricted local state. The exterior side owns the final output. -/
inductive Program (A B : Type) where
  | done (out : B → Bool)
  | localA (op : A → A) (rest : Program A B)
  | localB (op : B → B) (rest : Program A B)
  | sendA (bit : A → Bool) (update : Bool → B → B) (rest : Program A B)
  | sendB (bit : B → Bool) (update : Bool → A → A) (rest : Program A B)

variable {A B : Type}

def schedule : Program A B → List Turn
  | .done _ => []
  | .localA _ p | .localB _ p => schedule p
  | .sendA _ _ p => .fromBlock :: schedule p
  | .sendB _ _ p => .toBlock :: schedule p

def eval : Program A B → A → B → Bool
  | .done f, _, b => f b
  | .localA op p, a, b => eval p (op a) b
  | .localB op p, a, b => eval p a (op b)
  | .sendA bit update p, a, b => eval p a (update (bit a) b)
  | .sendB bit update p, a, b => eval p (update (bit b) a) b

def blockStrategy : (p : Program A B) → A → Sender (schedule p)
  | .done _, _ => ()
  | .localA op p, a => blockStrategy p (op a)
  | .localB _ p, a => blockStrategy p a
  | .sendA bit _ p, a => (bit a,blockStrategy p a)
  | .sendB _ update p, a => fun msg => blockStrategy p (update msg a)

def exteriorStrategy : (p : Program A B) → B → Receiver (schedule p)
  | .done f, b => f b
  | .localA _ p, b => exteriorStrategy p b
  | .localB op p, b => exteriorStrategy p (op b)
  | .sendA _ update p, b => fun msg => exteriorStrategy p (update msg b)
  | .sendB bit _ p, b => (bit b,exteriorStrategy p b)

theorem simulate (p : Program A B) (a : A) (b : B) :
    run (schedule p) (blockStrategy p a) (exteriorStrategy p b) = eval p a b := by
  induction p generalizing a b with
  | done => rfl
  | localA _ _ ih | localB _ _ ih | sendA _ _ _ ih | sendB _ _ _ ih => exact ih _ _

theorem interface_bound {k l pad : ℕ} (p : Program A B)
    (inside : (Fin k → Fin l → Bool) → A) (outside : Fin k × Fin l → B)
    (correct : ∀ r c b, eval p (inside b) (outside (r,c)) = true ↔
      covers (graph (D := Fin pad) r c b)) :
    k*l ≤ slots (schedule p) := by
  apply necessary (pad := pad)
  refine ⟨fun b => blockStrategy p (inside b),fun rc => exteriorStrategy p (outside rc),?_⟩
  intro r c b
  rw [simulate]
  exact correct r c b

end Alexrollo64.MatchingInterface
#print axioms Alexrollo64.MatchingInterface.interface_bound
