import MathiasRefinement
import MathiasProper

/-! Stage i makes simultaneous decisions for at most the powerset of i many stems. -/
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

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Parts_d / parts_m (ω s a R i d b) in M using I :=
  ⟪d ⊆ a ∧ b ⊆ a ∧ Full_d(ω,b) ∧ Formula.satisfies_cardinalLessOrEqual_iff(d,i) ∧
    (∀ x ∈ d, ∀ y ∈ b, x ∈ y) ∧ (∀ x ∈ b, x ∉ i) ∧
    ∀ u t, u ⊆ d → Join_d(s,u,t) → Passed_d(R,i,t,b)⟫

set_predicate Stage_d / stage_m (ω s a R i L) in M using I :=
  ⟪∃ d b, kpair_sat_l(L,d,b) ∧ Parts_d(ω,s,a,R,i,d,b)⟫
end

section
variable (M : Structure.{u})

set_predicate Extends_d / extends_m (L K) in M :=
  ⟪∃ d b e c, kpair_sat_l(L,d,b) ∧ kpair_sat_l(K,e,c) ∧
    d ⊆ e ∧ c ⊆ b ∧ ∀ x ∈ e, x ∈ d ∨ x ∈ b⟫

set_predicate Advances_d / advances_m (i L K) in M :=
  ⟪Extends_d(L,K) ∧ ∃ e c, kpair_sat_l(K,e,c) ∧ ∃ n ∈ e, i ∈ n⟫
end

theoremₛ cut_above (hw : M.IsOmega ω) (pool : StemPool_d pairs ω s a)
    (hn : M.mem n ω) :
    ∃ b, M.MemberSubset b a ∧ Full_d M ω b ∧ ∀ x, M.mem x b → M.mem n x := by
  obtainₛ c,law := ⟪x ∈ a | n ∈ x⟫
  obtain_dep ⟨b,ok,ba,bc⟩ := trim Z hw pool (c := c)
    ⟨n,hn,fun x hx nx => (law x).mpr ⟨hx,nx⟩⟩
  exact ⟨b,ba,ok.2.2.2.1,fun x hx => ((law x).mp (bc x hx)).2⟩

theoremₛ front_stem (hw : M.IsOmega ω) (pool : StemPool_d pairs ω s a)
    (hi : M.mem i ω) (part : Parts_d pairs ω s a R i d b)
    (ud : M.MemberSubset u d) (un : Join_d M s u t) : StemPool_d pairs ω t b := by
  have ua x hx := part.1 x (ud x hx)
  have base := shrink Z pool part.2.1 part.2.2.1
  have small := ZF.finite_subset_l pairs zf ⟨i,hi,part.2.2.2.1⟩ ud
  refine ⟨fun x hx => ((un x).mp hx).elim (pool.1 x) (fun h => pool.2.1 x (ua x h)),
    base.2.1,ZF.finite_union_l pairs zf hw pool.2.2.1 small un,base.2.2.2.1,?_⟩
  intro x hx y hy
  exact ((un x).mp hx).elim (fun h => base.2.2.2.2 x h y hy)
    (fun h => part.2.2.2.2.1 x (ud x h) y hy)

variable {B₀ : M.Domain → M.Domain → M.Domain → Prop}

theoremₛ round (hw : M.IsOmega ω) (rule : Rule pairs ω R B₀)
    (hi : M.mem i ω) (da : M.MemberSubset d a) (ba : M.MemberSubset b a)
    (full : Full_d M ω b) (size : M.CardinalLessOrEqual pairs d i)
    (sep : ∀ x, M.mem x d → ∀ y, M.mem y b → M.mem x y)
    (late : ∀ x, M.mem x b → ¬ M.mem x i)
    (ready : ∀ u t c, M.MemberSubset u d → Join_d M s u t →
      M.MemberSubset c b → Full_d M ω c → StemPool_d pairs ω t c ∧ B₀ i t c) :
    ∃ L c, Stage_d pairs ω s a R i L ∧ KPair_d M L d c ∧ M.MemberSubset c b := by
  obtain_dep ⟨X,power⟩ := ZF.exists_powerSet zf d
  obtain_dep ⟨c,cb,big,ok⟩ := refine_all Z hw rule hi full power ⟨i,hi,size⟩ ready
  obtain_dep ⟨L,lc⟩ := (pairs).total d c
  exact ⟨L,c,⟨d,c,lc,da,fun x hx => ba x (cb x hx),big,size,
    fun x hx y hy => sep x hx y (cb y hy),fun x hx => late x (cb x hx),
    fun u t ud => ok u ((power u).mpr ud) t⟩,lc,cb⟩

/-- Stage zero has only the original stem. -/
theoremₛ start (hw : M.IsOmega ω) (rule : Rule pairs ω R B₀)
    (pool : StemPool_d pairs ω s a) (ho : M.mem o ω) (empty : ∀ x, ¬ M.mem x o)
    (init : ∀ b, M.MemberSubset b a → Full_d M ω b → B₀ o s b) :
    ∃ L, Stage_d pairs ω s a R o L := by
  obtainₛ f,hf := ⟪o ↪ o⟫ using pairs via (fun _ h => h)
  obtain_dep ⟨L,c,stage,_⟩ := round Z hw rule ho (fun x hx => (empty x hx).elim)
    (fun _ h => h) pool.2.2.2.1 ⟨f,hf⟩ (fun x hx => (empty x hx).elim)
    (fun x _ => empty x) (s := s) (by
      intro u t b uo un sub big
      have eq := Z.1.eq_of_same_members t s (fun x => (un x).trans
        (or_iff_left (fun hx => empty x (uo x hx))))
      subst t
      exact ⟨shrink Z pool sub big,init b sub big⟩)
  exact ⟨L,stage⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport
