import Formalizations.CHBracket.PowerClosure

/-!
# Reading a table back in the source

If a list of fixed points belongs to the source, every subset of its
range in the ultrapower belongs to the source. Apply this to the
ordered pairs of indices. We include a single enumeration as part
of the original hereditary parameter.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}


def pairList (u : ℵ₀ < κ) (i : Stage κ) : Z :=
  (idx ((codec u).symm i).1).pair (idx ((codec u).symm i).2)

theorem pairList_at (u : ℵ₀ < κ) (i j : Stage κ) :
    pairList u (codec u (i,j)) = (idx i).pair (idx j) := by
  rw [pairList,Equiv.symm_apply_apply]

theorem pairList_light (u : ℵ₀ < κ) : Reflection.Light κ (graphOn (pairList u)) := by
  have b := Reflection.light_k u.le
  refine Reflection.light_sequence u.le (mk_ord_toType κ).le fun i => ?_
  exact (b.down (entry i)).pair u.le ((b.down (entry _)).pair u.le (b.down (entry _)))

namespace InternalPower.Source
variable (S : Source κ)

theorem readBack {f : Stage κ → Z} (g : graphOn f ∈ S.W.U) (fixed : ∀ i, S.j (f i) = f i)
    {T : Z} (m : T ∈ S.world.U) (s : ∀ z ∈ T, ∃ i, f i = z) : T ∈ S.W.U := by
  let a : S.T := ⟨fun i => ⟨f i,(World.components g (graphOn_iff.mpr rfl)).2⟩,g⟩
  let p : Test 3 := .ex (.both (.edge 2 1 0) (.mem 0 3))
  let A := {i | f i ∈ T}
  have ha : subsetCode A ∈ S.world.U := by
    refine World.section_of S.xbase p ![S.j (graphOn f),T]
      (by intro i;fin_cases i <;> [exact S.maps g;exact m]) _ ?_
    intro i
    change (∃ y ∈ S.world.U, (idx i).pair y ∈ S.j a.code ∧ y ∈ T) ↔ f i ∈ T
    constructor
    · rintro ⟨y,v,e,h⟩
      have b : S.j (f i) = y := (S.old_value a i v).mp e
      rwa [← fixed i,b]
    intro l
    exact ⟨_,World.down m l,(S.old_value a i (World.down m l)).mpr (fixed i),l⟩
  refine World.imageOf g (S.backward (code_subset _) ha) T ?_
  intro z
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := s z h
    exact ⟨i,mem_code.mpr h,rfl⟩
  rintro ⟨i,b,rfl⟩
  exact mem_code.mp b

def Listed : Prop := graphOn (pairList S.unc) ∈ S.W.U

theorem tableBack (g : S.Listed) {T : Z} (m : T ∈ S.world.U)
    (s : ∀ z ∈ T, ∃ x ∈ K κ, ∃ y ∈ K κ, z = ZFSet.pair x y) : T ∈ S.W.U := by
  refine S.readBack (f := pairList S.unc) g ?_ m ?_
  · intro i
    obtain ⟨⟨x,y⟩,rfl⟩ := (codec S.unc).surjective i
    rw [pairList_at]
    have t := S.embedding.ordered (S.seed.src x) (S.seed.src y)
    change S.j ((idx x).pair (idx y)) = (S.j (idx x)).pair (S.j (idx y)) at t
    rwa [S.fixed,S.fixed] at t
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := s z hz
  obtain ⟨i,rfl⟩ := entries.mp hx
  obtain ⟨j,rfl⟩ := entries.mp hy
  exact ⟨_,pairList_at S.unc i j⟩

theorem graphBack (g : S.Listed) {f : Stage κ → Stage κ} (m : graph f ∈ S.world.U) :
    graph f ∈ S.W.U := by
  refine S.tableBack g m ?_
  intro z h
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
  exact ⟨_,entry _,_,entry _,rfl⟩

end InternalPower.Source
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
