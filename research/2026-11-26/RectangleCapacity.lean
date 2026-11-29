import RectangleEncoding
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

namespace Alexrollo64.RectangleEncoding

theorem capacity {k l states pad : Nat}
    (encode : (Fin k → Fin l → Bool) → Fin states)
    (decode : Fin k → Fin l → Fin states → Prop)
    (correct : ∀ r c b, decode r c (encode b) ↔ covers (graph (D := Fin pad) r c b)) :
    2 ^ (k*l) ≤ states := by
  have h := Fintype.card_le_of_injective encode (fun _ _ eq => injective_block encode decode correct _ _ eq)
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← Nat.pow_mul, Nat.mul_comm l k] using h

end Alexrollo64.RectangleEncoding
#print axioms Alexrollo64.RectangleEncoding.capacity
