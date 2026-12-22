import Formalizations.UniversalNull.OpposingSection
import Formalizations.UniversalNull.FiniteRequirements

/-! Simultaneous opposition by internal finite induction. At the
unprocessed terminals the original constant labels are still available. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
    (labels : Cond_order_d M K L K) (great : ∀ p, M.mem p K → ent p a L)
    (tapes : UnaryBook_d pairs w P F π)
    (group : JointAction_d pairs w P X π B R b A T C D V F G ψ)
    (inv : ∀ h, M.mem h G → ent Y Y h)

section
variable (M : Structure.{u})
set_predicate Paid_d / paid_m (B R b C S Y w k n i J p) in M :=
  ⟪∃ j ∈ w, ∃ l ∈ w, ∃ r ∈ w, entry_sat_l(i,j,J) ∧ Formula.satisfies_isSuccessor_iff(l,j) ∧
    Formula.satisfies_isSuccessor_iff(r,l) ∧ opposes_sat_l(B,R,b,C,S,Y,w,k,n,i,r,p)⟫

set_predicate Processing_d / processing_m (B R b C S Y w P K k n I J p A) in M :=
  ⟪∃ q ∈ B, entry_sat_l(q,p,R) ∧ (∀ i ∈ A, Paid_d(B,R,b,C,S,Y,w,k,n,i,J,q)) ∧
    ∀ i ∈ I, i ∉ A → ∃ d ∈ K, constantOn_sat_l(P,k,n,i,q,d)⟫
end

include Z in
theoremₛ word_eq (power : pow I n) (hi : M.mem i I) (hj : M.mem j I)
    (ix : Agree_d M n i x) (jx : Agree_d M n j x) : i = j := by
  have eq := link ix (flip jx)
  exact Z.1.eq_of_same_members _ _ fun d =>
    ⟨fun h => (eq d ((power i).mp hi d h)).mp h,fun h => (eq d ((power j).mp hj d h)).mpr h⟩

include enum onto hw py sys ord top names pool step fam labels great tapes group inv reg in
theoremₛ oppose_all (hy : M.mem Y D) (many : Opponents_d M w P K L B R b C S Y)
    (hk : M.mem k w) (hn : M.mem n w) (hp : M.mem p B) (level : Level_d M w P a p n)
    (power : pow I n) (idx : M.IsSetInjectionFromTo pairs J I w) :
    ∃ q, M.mem q B ∧ ent q p R ∧ ∀ i, M.mem i I → Paid_d M B R b C S Y w k n i J q := by
  obtainₛ U,pu := ⟪𝒫(I)⟫
  obtainₛ V₀,read := ⟪Z' ∈ U | processing_sat_l(B,R,b,C,S,Y,w,P,K,k,n,I,J,p,Z')⟫
  suffices done : Processing_d M B R b C S Y w P K k n I J p I by
    obtain_dep ⟨q,hq,qp,paid,_⟩ := done
    exact ⟨q,hq,qp,paid⟩
  refine finite_requirements Z hw (small_words Z hw hn power) pu read ?_ ?_
  · intro A zero
    refine ⟨p,hp,ord.refl p hp,fun i hi => (zero i hi).elim,?_⟩
    intro i hi _
    have ip := (py i).mpr (fun x h => (hw.isOrdinal kp).transitive n hn x ((power i).mp hi x h))
    obtain_dep ⟨d,hd,pd⟩ := lookup Z sys.1 ((sys.2.1 p).mp hp).1 hk ip
    exact ⟨d,hd,fun x hx ix => level.2 k hk i ip x hx ix d pd⟩
  rintro A₀ i A₁ _ hi ⟨q,hq,qp,prev,rest⟩ ins
  by_cases old : M.mem i A₀
  · have eq := Z.1.eq_of_same_members A₁ A₀ (fun j => (ins j).trans
      ⟨fun h => h.elim id (fun e => e.symm ▸ old),Or.inl⟩)
    subst A₁
    exact ⟨q,hq,qp,prev,rest⟩
  obtain_dep ⟨d,hd,cell⟩ := rest i hi old
  obtain_dep ⟨j,hj,ij⟩ := idx.1.2.2 i hi
  obtain_dep ⟨l,sl,hl⟩ := hw.1.2 j hj
  obtain_dep ⟨r,sr,hr⟩ := hw.1.2 l hl
  obtain_dep ⟨v,hv,vq,paid,keep⟩ := oppose_at Z enum onto hw py sys ord top names pool step reg fam
    labels great tapes group inv hy many hk hn hr hq hd cell
  refine ⟨v,hv,ord.trans v q p hv hq hp vq qp,?_,?_⟩
  · intro x hx
    rcases (ins x).mp hx with h | rfl
    · obtain_dep ⟨u,hu,y,hy,z,hz,xu,sy,sz,ok⟩ := prev x h
      exact ⟨u,hu,y,hy,z,hz,xu,sy,sz,opposes_down ord step hq hv vq ok⟩
    exact ⟨j,hj,l,hl,r,hr,ij,sl,sr,paid⟩
  intro y hy no
  obtain_dep ⟨a,ha,fixed⟩ := rest y hy (fun h => no ((ins y).mpr (.inl h)))
  exact ⟨a,ha,fun x hx yx => keep x hx
    (fun ix => no ((ins y).mpr (.inr (word_eq Z power hy hi yx ix)))) a (fixed x hx yx)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
