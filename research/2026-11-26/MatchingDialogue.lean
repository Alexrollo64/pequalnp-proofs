import MatchingQueries

namespace Alexrollo64.MatchingDialogue
open RectangleEncoding

inductive Turn where
  | fromBlock | toBlock

/-- A deterministic block strategy for a fixed direction at each bit. -/
def Sender : List Turn → Type
  | [] => Unit
  | .fromBlock :: rest => Bool × Sender rest
  | .toBlock :: rest => Bool → Sender rest

/-- The exterior party decides the final answer. -/
def Receiver : List Turn → Type
  | [] => Bool
  | .fromBlock :: rest => Bool → Receiver rest
  | .toBlock :: rest => Bool × Receiver rest

def run : (s : List Turn) → Sender s → Receiver s → Bool
  | [], _, verdict => verdict
  | .fromBlock :: s, (bit, tail), recv => run s tail (recv bit)
  | .toBlock :: s, send, (bit, tail) => run s (send bit) tail

/-- One stored answer bit per possible sequence of earlier incoming bits. -/
def slots : List Turn → ℕ
  | [] => 0
  | .fromBlock :: s => 1 + slots s
  | .toBlock :: s => 2 * slots s

instance senderFinite : (s : List Turn) → Fintype (Sender s)
  | [] => inferInstanceAs (Fintype Unit)
  | .fromBlock :: s =>
    letI := senderFinite s
    inferInstanceAs (Fintype (Bool × Sender s))
  | .toBlock :: s =>
    letI := senderFinite s
    inferInstanceAs (Fintype (Bool → Sender s))

theorem strategies (s : List Turn) : Fintype.card (Sender s) = 2 ^ slots s := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    cases t with
    | fromBlock =>
      change Fintype.card (Bool × Sender s) = 2 ^ (1 + slots s)
      rw [Fintype.card_prod, Fintype.card_bool,ih,pow_add,pow_one]
    | toBlock =>
      change Fintype.card (Bool → Sender s) = 2 ^ (2 * slots s)
      rw [Fintype.card_fun,Fintype.card_bool,ih,Nat.mul_comm 2,pow_mul]

def Solves (k l pad : ℕ) (s : List Turn) :=
  ∃ (send : (Fin k → Fin l → Bool) → Sender s)
    (recv : Fin k × Fin l → Receiver s),
    ∀ r c b, run s (send b) (recv (r,c)) = true ↔ covers (graph (D := Fin pad) r c b)

theorem necessary {k l pad : ℕ} {s : List Turn} (h : Solves k l pad s) : k*l ≤ slots s := by
  obtain ⟨send,recv,correct⟩ := h
  let decode := fun (r : Fin k) (c : Fin l) (table : Sender s) => run s table (recv (r,c)) = true
  have inj : Function.Injective send := fun _ _ eq => injective_block send decode correct _ _ eq
  have card := Fintype.card_le_of_injective send inj
  rw [strategies] at card
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← Nat.pow_mul,Nat.mul_comm l k] using card


/-- Addresses of bits that a receiver can select by its earlier messages. -/
def Address : List Turn → Type
  | [] => Empty
  | .fromBlock :: s => Option (Address s)
  | .toBlock :: s => Bool × Address s

instance addressFinite : (s : List Turn) → Fintype (Address s)
  | [] => inferInstanceAs (Fintype Empty)
  | .fromBlock :: s =>
    letI := addressFinite s
    inferInstanceAs (Fintype (Option (Address s)))
  | .toBlock :: s =>
    letI := addressFinite s
    inferInstanceAs (Fintype (Bool × Address s))

theorem address_count (s : List Turn) : Fintype.card (Address s) = slots s := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    cases t with
    | fromBlock =>
      change Fintype.card (Option (Address s)) = 1 + slots s
      rw [Fintype.card_option,ih,Nat.add_comm]
    | toBlock =>
      change Fintype.card (Bool × Address s) = 2 * slots s
      rw [Fintype.card_prod,Fintype.card_bool,ih]

def store : (s : List Turn) → (Address s → Bool) → Sender s
  | [], _ => ()
  | .fromBlock :: s, v => (v none, store s (fun a => v (some a)))
  | .toBlock :: s, v => fun b => store s (fun a => v (b,a))

def constant : (s : List Turn) → Bool → Receiver s
  | [], b => b
  | .fromBlock :: s, b => fun _ => constant s b
  | .toBlock :: s, b => (false,constant s b)

theorem run_constant (s : List Turn) (v : Sender s) (b : Bool) :
    run s v (constant s b) = b := by
  induction s with
  | nil => rfl
  | cons t s ih => cases t <;> exact ih _

def lookup : (s : List Turn) → Address s → Receiver s
  | [], a => nomatch a
  | .fromBlock :: s, none => fun b => constant s b
  | .fromBlock :: s, some a => fun _ => lookup s a
  | .toBlock :: s, (b,a) => (b,lookup s a)

theorem read_back (s : List Turn) (v : Address s → Bool) (a : Address s) :
    run s (store s v) (lookup s a) = v a := by
  induction s with
  | nil => exact nomatch a
  | cons t s ih =>
    cases t with
    | fromBlock =>
      change Option (Address s) at a
      cases a with
      | none => exact run_constant s _ _
      | some i => exact ih _ i
    | toBlock =>
      obtain ⟨b,i⟩ := a
      exact ih _ i

theorem sufficient {k l pad : ℕ} {s : List Turn} (space : k*l ≤ slots s) :
    Solves k l pad s := by
  classical
  obtain ⟨loc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k × Fin l) ≤ Fintype.card (Address s) by
      simpa only [Fintype.card_prod,Fintype.card_fin,address_count] using space)
  let values (b : Fin k → Fin l → Bool) (a : Address s) :=
    if h : ∃ p, loc p = a then b h.choose.1 h.choose.2 else false
  refine ⟨fun b => store s (values b),fun p => lookup s (loc p),?_⟩
  intro r c b
  rw [read_back,readCell]
  let p : Fin k × Fin l := (r,c)
  have e : ∃ u, loc u = loc p := ⟨p,rfl⟩
  change (if h : ∃ u, loc u = loc p then b h.choose.1 h.choose.2 else false) = true ↔ _
  rw [dite_eq_left e,show e.choose = p from loc.injective e.choose_spec]

theorem exact_capacity {k l pad : ℕ} {s : List Turn} :
    Solves k l pad s ↔ k*l ≤ slots s := ⟨necessary,sufficient⟩

end Alexrollo64.MatchingDialogue
#print axioms Alexrollo64.MatchingDialogue.exact_capacity
