import Formalizations.UniversalNull.BoundedTower
import Formalizations.UniversalNull.TransposeProfiles

/-! One generic realizes every digit in an internally finite list, together with a prescribed event. No enumeration of the internal mesh is used. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (st : State_d pairs B S z U)
    (fv : fn V n.val A) (pg : Profile_d pairs w n.val g)
    (read : ∀ i, M.mem i n.val → ∀ v r, ent i v V → ent i r g → Reading_d pairs w T U v r)
    (truth : TruthDigits_d M w D R b t A B T)
    (nt : NamedCharge_d M w D R b A E o t)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)

variable (M : Structure.{u}) in
set_predicate CommonMarks_d / commonMarks_m (T U V n g I) in M :=
  ⟪∃ W ∈ U, ∀ i ∈ I, ∀ v r k, entry_sat_l(i,v,V) → entry_sat_l(i,r,g) →
    entry_sat_l(n,k,r) → ∃ Y, mark_sat_l(T,v,n,k,Y) ∧ W ⊆ Y⟫

include st reg fv pg read in
theoremₛ common_marks : CommonMarks_d M T U V n.val g n.val := by
  let N := n.val
  obtainₛ P,pw := ⟪𝒫(N)⟫
  obtainₛ H,cut := ⟪I ∈ P | commonMarks_sat_l(T,U,V,N,g,I)⟫
  apply finite_requirements Z hw n.small pw cut
  · intro I empty
    obtain_dep ⟨W,wu⟩ := st.1.2.2.1
    exact ⟨W,wu,fun i hi => (empty _ hi).elim⟩
  rintro I j K _ hj ⟨W,wu,keep⟩ ins
  obtain_dep ⟨u,_,ju⟩ := fv.2.2 _ hj
  have digitRead := read _ hj _ _ ju (voter_entry Z pg hj)
  let l := term Z pg n hj
  obtain_dep ⟨Y,yu,mark⟩ := (digitRead.2 _ n.mem _ l.mem).mp (digit_entry digitRead.1 n)
  obtain_dep ⟨C,cu,cw,cy⟩ := st.1.2.2.2 _ wu _ yu
  refine ⟨C,cu,?_⟩
  intro i hi v r k iv ir nk
  rcases (ins i).mp hi with old|rfl
  · obtain_dep ⟨X,m,wx⟩ := keep i old v r k iv ir nk
    exact ⟨X,m,fun p pc => wx _ (((reg.2.2 _ _).mp cw).2.2 p pc)⟩
  obtain rfl := fv.1.2 _ _ _ iv ju
  have e := (pg _ hj).choose_spec.2.2 _ ir
  subst r
  have e' := digitRead.1.1.1.2 _ _ _ nk (digit_entry digitRead.1 n)
  subst k
  exact ⟨Y,mark,((reg.2.2 _ _).mp cy).2.2⟩

include st reg fv pg read ord onto in
theoremₛ simultaneous_digits (wu : M.mem W U) :
    ∃ Γ, Generic_d M D R D Γ ∧ (∃ p, Γ p ∧ M.mem p W) ∧
      ∀ i, M.mem i n.val → ∀ v r k, ent i v V → ent i r g → ent n.val k r →
        ∃ Y, Mark_d M T v n.val k Y ∧ ∃ p, Γ p ∧ M.mem p Y := by
  obtain_dep ⟨C,cu,all⟩ := common_marks Z hw n reg st fv pg read
  obtain_dep ⟨Γ,gen,hit,p,gp,pc⟩ := two_hits Z enum onto ord reg st wu cu
  refine ⟨Γ,gen,hit,?_⟩
  intro i hi v r k iv ir nk
  obtain_dep ⟨Y,mark,cy⟩ := all _ hi _ _ _ iv ir nk
  exact ⟨Y,mark,p,gp,cy p pc⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
