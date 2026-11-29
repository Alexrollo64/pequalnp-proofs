import Std

namespace Alexrollo64.PairEncoding

/-- A 3 by 3 bipartite graph in row-major order. -/
def matching (g : BitVec 9) : Bool :=
  let e := g.getLsbD
  (e 0 && e 4 && e 8) || (e 0 && e 5 && e 7) || (e 1 && e 3 && e 8) ||
  (e 1 && e 5 && e 6) || (e 2 && e 3 && e 7) || (e 2 && e 4 && e 6)

def fill (g : BitVec 9) (i j : Fin 9) (a b : Bool) : BitVec 9 :=
  (g ||| (if a then (1 <<< i.val) else 0)) ||| (if b then (1 <<< j.val) else 0)

/-- Removing the distinguished edge from a permutation leaves just two edges. -/
def contexts : List (BitVec 9) :=
  [272,257,17,160,129,33,264,258,10,96,66,34,136,132,12,80,68,20]

def reads (i j : Fin 9) (first : Bool) (g : BitVec 9) : Bool :=
  !g.getLsbD i.val && !g.getLsbD j.val &&
  [false,true].all (fun a => [false,true].all fun b =>
    matching (fill g i j a b) == (if first then a else b))

set_option maxRecDepth 4096 in
theorem contexts_exist : ∀ i j : Fin 9, i ≠ j →
    contexts.any (reads i j true) = true ∧ contexts.any (reads i j false) = true := by
  decide +kernel

/-- Any joint encoding of these two edges that suffices in every exterior
context must retain both bits, even if the decoder depends on the context. -/
theorem injective_pair {α : Type} (i j : Fin 9) (different : i ≠ j)
    (encode : Bool × Bool → α) (decode : BitVec 9 → α → Bool)
    (correct : ∀ g : BitVec 9, g.getLsbD i.val = false → g.getLsbD j.val = false →
      ∀ a b, decode g (encode (a,b)) = matching (fill g i j a b)) :
    ∀ x y, encode x = encode y → x = y := by
  have extract (pick : Bool) (w : contexts.any (reads i j pick) = true)
      (x y : Bool × Bool) (h : encode x = encode y) :
      (if pick then x.1 else x.2) = (if pick then y.1 else y.2) := by
    obtain ⟨g,_,ok⟩ := List.any_eq_true.mp w
    simp only [reads,Bool.and_eq_true,Bool.not_eq_true',List.all_cons,List.all_nil,
      Bool.and_true] at ok
    have val (a b : Bool) : matching (fill g i j a b) = (if pick then a else b) := by
      cases a <;> cases b <;> simp_all
    rw [← val,← val,← correct g ok.1.1 ok.1.2,← correct g ok.1.1 ok.1.2,h]
  intro x y h
  have w := contexts_exist i j different
  exact Prod.ext (extract true w.1 x y h) (extract false w.2 x y h)

end Alexrollo64.PairEncoding
#print axioms Alexrollo64.PairEncoding.injective_pair
