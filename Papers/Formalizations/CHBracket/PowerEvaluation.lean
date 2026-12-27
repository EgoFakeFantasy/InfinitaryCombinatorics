import Formalizations.CHBracket.PowerTrace
import Formalizations.CHBracket.RankParameter

/-!
# Evaluating images of functions at the seed

The representative of a point is a graph belonging to the source.
In the transitive collapse its image evaluated at κ is the point
itself. The image evaluated at a smaller ordinal is the image of
the corresponding value.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower

abbrev Rep.code {W : World} (a : Rep W κ) := graphOn fun i => (a.f i).val

namespace Source
variable (S : Source κ)

theorem test_los {n : ℕ} (p : Test n) (a : Fin n → S.T) :
    ∀ᶠ i in S.U, p.eval S.world (fun t => S.collapse (a t)) ↔
      p.eval S.W (fun t => ((a t).f i).val) := by
  refine (S.los p.form a (fun _ => S.diag)).mono fun i h => ?_
  exact ((p.truth S.world (S.target a (fun _ => S.diag))).symm.trans h).trans
    (p.truth S.W (S.source a (fun _ => S.diag) i))

theorem orders_image : S.world.hasWellOrders := by
  intro x hx
  obtain ⟨a,rfl⟩ := S.elems.mp hx
  apply (Matching.listed_iff (W := S.world) (S.hit a)).mp
  obtain ⟨i,e⟩ := (S.test_los Matching.listed ![a]).exists
  have b : (fun t => S.collapse (![a] t)) = ![S.collapse a] := by
    funext t
    fin_cases t
    rfl
  have c : (fun t => ((![a] t).f i).val) = ![(a.f i).val] := by
    funext t
    fin_cases t
    rfl
  rw [b,c] at e
  exact e.mpr ((Matching.listed_iff (W := S.W) (a.f i).property).mpr (S.orders _ (a.f i).property))

theorem seed_value (a : S.T) {y : Z} (hy : y ∈ S.world.U) :
    (K κ).pair y ∈ S.j a.code ↔ S.collapse a = y := by
  obtain ⟨b,rfl⟩ := S.elems.mp hy
  let f := S.const ⟨a.code,a.graph⟩
  have h := S.test_los (.edge 2 0 1) ![S.diag,b,f]
  change ∀ᶠ i in S.U, (S.collapse S.diag).pair (S.collapse b) ∈ S.collapse f ↔
    (idx i).pair (b.f i).val ∈ a.code at h
  rw [S.diagonal] at h
  rw [S.j_val ⟨a.code,a.graph⟩]
  constructor
  · intro e
    exact S.congruent (h.mono fun i l => Subtype.ext (graphOn_iff.mp (l.mp e)))
  intro e
  obtain ⟨i,u,v⟩ := (h.and (S.identify a b e)).exists
  exact u.mpr (graphOn_iff.mpr (congrArg Subtype.val v))

theorem old_value (a : S.T) (i : Stage κ) {y : Z} (hy : y ∈ S.world.U) :
    (idx i).pair y ∈ S.j a.code ↔ S.j (a.f i).val = y := by
  let p : Test 3 := .all (.equiv (.edge 3 2 0) (.eq 1 0))
  have e : ∀ z ∈ S.world.U, (S.j (idx i)).pair z ∈ S.j a.code ↔ S.j (a.f i).val = z :=
    (S.embedding.iff p ![(a.f i).val,idx i,a.code]
      (by intro j; fin_cases j <;> [exact (a.f i).property; exact S.seed.src i; exact a.graph])).mp
      (fun _ _ => graphOn_iff)
  rw [S.fixed] at e
  exact e _ hy

theorem xbase : K κ ∈ S.world.U := S.seed.dst

end Source
end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
