import RectangleEncoding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

namespace Alexrollo64.MatchingQueries
open RectangleEncoding

/-- The exterior selects one query, and the block returns a word of fixed width. -/
def Protocol (k l queries width pad : ℕ) : Prop :=
  ∃ (ask : Fin k × Fin l → Fin queries)
    (reply : (Fin k → Fin l → Bool) → Fin queries → Fin width → Bool)
    (verdict : Fin k × Fin l → (Fin width → Bool) → Prop),
    ∀ r c b, verdict (r,c) (reply b (ask (r,c))) ↔ covers (graph (D := Fin pad) r c b)

theorem necessary {k l queries width pad : ℕ} (h : Protocol k l queries width pad) :
    k*l ≤ queries*width := by
  obtain ⟨ask,reply,verdict,correct⟩ := h
  let decode := fun (r : Fin k) (c : Fin l) (table : Fin queries → Fin width → Bool) =>
    verdict (r,c) (table (ask (r,c)))
  have inj : Function.Injective reply := fun _ _ eq => injective_block reply decode correct _ _ eq
  have card := Fintype.card_le_of_injective reply inj
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← Nat.pow_mul,
    Nat.mul_comm l k,Nat.mul_comm width queries] using card

/-- Pack the cells into query-sized groups and return all bits in the chosen group. -/
theorem sufficient {k l queries width pad : ℕ} (space : k*l ≤ queries*width) :
    Protocol k l queries width pad := by
  classical
  let slot (p : Fin k × Fin l) : Fin queries × Fin width :=
    finProdFinEquiv.symm (Fin.castLE space (finProdFinEquiv p))
  have inj : Function.Injective slot := by
    intro p q eq
    apply finProdFinEquiv.injective
    apply Fin.ext
    have e := congrArg (fun z : Fin queries × Fin width => (finProdFinEquiv z).val) eq
    simpa only [slot, Equiv.apply_symm_apply, Fin.val_castLE] using e
  let reply := fun (b : Fin k → Fin l → Bool) (q : Fin queries) (w : Fin width) =>
    if h : ∃ p, slot p = (q,w) then b h.choose.1 h.choose.2 else false
  refine ⟨fun p => (slot p).1,reply,fun p word => word (slot p).2 = true,?_⟩
  intro r c b
  rw [readCell]
  let p : Fin k × Fin l := (r,c)
  have ex : ∃ p', slot p' = ((slot p).1,(slot p).2) := ⟨p,rfl⟩
  change (if h : ∃ p', slot p' = ((slot p).1,(slot p).2) then b h.choose.1 h.choose.2 else false) = true ↔ _
  rw [dite_eq_left ex, show ex.choose = p from inj ex.choose_spec]

theorem exact_capacity {k l queries width pad : ℕ} :
    Protocol k l queries width pad ↔ k*l ≤ queries*width :=
  ⟨necessary,sufficient⟩

end Alexrollo64.MatchingQueries
#print axioms Alexrollo64.MatchingQueries.exact_capacity
