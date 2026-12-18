import MathiasStage

/-! Successors of the internal Mathias fusion. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mathias
variable {ω top w z₀ o e N θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

/-- The old sub-stem may take or skip n. Its new reservoir
starts strictly above n in both cases. -/
theoremₛ optional (hw : M.IsOmega ω) (pool : StemPool_d pairs ω s a)
    (hn : M.mem n a) (_st : M.MemberSubset s t)
    (more : ∀ x, M.mem x t → M.mem x s ∨ x = n)
    (ca : M.MemberSubset c a) (big : Full_d M ω c)
    (late : ∀ x, M.mem x c → M.mem n x) : StemPool_d pairs ω t c := by
  obtain_dep ⟨u,ins⟩ := KP.exists_insert kp s n
  have sub : M.MemberSubset t u := fun x hx => (ins x).mpr (more x hx)
  refine ⟨?_,fun x hx => pool.2.1 x (ca x hx),
    ZF.finite_subset_l pairs zf (ZF.finite_insert_l pairs zf hw pool.2.2.1 ins) sub,big,?_⟩
  · intro x hx
    rcases more x hx with old | rfl
    · exact pool.1 x old
    exact pool.2.1 x hn
  intro x hx y hy
  rcases more x hx with old | rfl
  · exact pool.2.2.2.2 x old y (ca y hy)
  exact late y hy

/-- Reserve one point greater than i before meeting the next test.
No extension has to contain that point. -/
theoremₛ advance {B₀ : M.Domain → M.Domain → M.Domain → Prop}
    (hw : M.IsOmega ω) (rule : Rule pairs ω R B₀) (pool : StemPool_d pairs ω s a)
    (hi : M.mem i ω) (ij : M.SuccessorOf j i) (old : Stage_d pairs ω s a R i L) :
    ∃ K, Stage_d pairs ω s a R j K ∧ Advances_d M i L K := by
  obtain_dep ⟨d,b,ld,part⟩ := old
  obtain_dep ⟨n,nb,above⟩ := part.2.2.1 i hi
  have base := shrink Z pool part.2.1 part.2.2.1
  have hn := base.2.1 n nb
  obtain_dep ⟨c,cb,big,late⟩ := cut_above Z hw base hn
  obtain_dep ⟨e,ins⟩ := KP.exists_insert kp d n
  have ea : M.MemberSubset e a := by
    intro x hx
    rcases (ins x).mp hx with h | rfl
    · exact part.1 x h
    exact part.2.1 x nb
  have sep x (hx : M.mem x e) y (hy : M.mem y c) : M.mem x y := by
    rcases (ins x).mp hx with h | rfl
    · exact part.2.2.2.2.1 x h y (cb y hy)
    exact late y hy
  have stop x (hx : M.mem x c) : ¬ M.mem x j := by
    intro xj
    have xi : M.mem x n := by
      rcases (ij x).mp xj with prev | same
      · exact ((hw.isOrdinal kp).mem hn).transitive i above x prev
      exact (Z.1.eq_of_same_members x i same).symm ▸ above
    exact KP.mem_irrefl_d kp n (((hw.isOrdinal kp).mem hn).transitive x xi n (late x hx))
  obtain_dep ⟨k,sk,hk⟩ := hw.1.2 i hi
  have hj : M.mem j ω := sk.eq Z.1 ij ▸ hk
  have size := ZF.insert_bound_l pairs zf ij part.2.2.2.1 ins
  obtain_dep ⟨K,y,fresh,ky,yc⟩ := round Z hw rule hj ea
    (fun x hx => part.2.1 x (cb x hx)) big size sep stop (s := s) (by
      intro u t v ue un vc full
      obtain_dep ⟨w,cut⟩ := KP.intersection_exists_d kp u d
      obtainₛ r,join := ⟪s ∪ w⟫
      have wd : M.MemberSubset w d := fun x hx => ((cut x).mp hx).2
      have prev := front_stem Z hw pool hi part wd join
      have rt : M.MemberSubset r t := by
        intro x hx
        exact (un x).mpr (((join x).mp hx).imp_right (fun h => ((cut x).mp h).1))
      have more x (hx : M.mem x t) : M.mem x r ∨ x = n := by
        rcases (un x).mp hx with h | h
        · exact Or.inl ((join x).mpr (Or.inl h))
        rcases (ins x).mp (ue x h) with z | z
        · exact Or.inl ((join x).mpr (Or.inr ((cut x).mpr ⟨h,z⟩)))
        exact Or.inr z
      have vb : M.MemberSubset v b := fun x hx => cb x (vc x hx)
      have now := optional Z hw prev nb rt more vb full (fun x hx => late x (vc x hx))
      exact ⟨now,rule.next i j r b t v n hi ij prev (part.2.2.2.2.2.2 w r wd join)
        nb rt more vb now⟩)
  refine ⟨K,fresh,⟨d,b,e,y,ld,ky,fun x hx => (ins x).mpr (.inl hx),
    fun x hx => cb x (yc x hx),?_⟩,e,y,ky,n,(ins n).mpr (.inr rfl),above⟩
  intro x hx
  rcases (ins x).mp hx with h | rfl
  · exact .inl h
  exact .inr nb

include Z in
theorem extends_trans (h : Extends_d M L K) (g : Extends_d M K X) : Extends_d M L X := by
  obtain_dep ⟨d,b,e,c,ld,ke,de,cb,left⟩ := h
  obtain_dep ⟨e',c',f,a,ke',xf,ef,ac,right⟩ := g
  obtain ⟨rfl,rfl⟩ := pairs.injective ke ke'
  exact ⟨d,b,f,a,ld,xf,fun x hx => ef x (de x hx),fun x hx => cb x (ac x hx),
    fun x hx => (right x hx).elim (left x) (fun h => .inr (cb x h))⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport
