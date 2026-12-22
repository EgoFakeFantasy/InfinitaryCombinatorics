import Formalizations.UniversalNull.CheckedMarks
import Formalizations.UniversalNull.VoterColumn
import Formalizations.UniversalNull.MeanOrder

/-! A voter cannot distinguish tables with compatible digits on intersecting truth values. The same holds after taking any of the panel means. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Average Samples.Mesh

variable (M : Structure.{u}) in
set_predicate MarkAgreement_d / markAgreement_m (w T x U y) in M :=
  ⟪∀ n ∈ w, ∀ i ∈ w, ∀ j ∈ w, ∀ X Y, Pricing.mark_sat_l(T,x,n,i,X) →
    Pricing.mark_sat_l(U,y,n,j,Y) → (∃ p ∈ X, p ∈ Y) →
    (∀ a ∈ i, a ∈ j ∨ Formula.satisfies_extensionalEq_iff_eq(a,j)) ∧
    (∀ a ∈ j, a ∈ i ∨ Formula.satisfies_extensionalEq_iff_eq(a,i))⟫

variable (reg : Forest.Regular_d M B R K H z)

include Z reg in
theoremₛ agrees_reading (ag : MarkAgreement_d M w T x U y)
    (st : Birth.State_d pairs K H z W) (p : Reading_d pairs w T W x r) (q : Reading_d pairs w U W y s) :
    ValueEq_d M r s := by
  have near n i j (ni : ent n i r) (nj : ent n j s) :
      (∀ a, M.mem a i → M.mem a j ∨ a = j) ∧ (∀ a, M.mem a j → M.mem a i ∨ a = i) := by
    have hn := p.1.1.input_mem_of_pairMember ni
    have hi := p.1.1.output_mem_of_pairMember ni
    have hj := q.1.1.output_mem_of_pairMember nj
    obtain ⟨X,hx,mx⟩ := (p.2 _ hn _ hi).mp ni
    obtain ⟨Y,hy,my⟩ := (q.2 _ hn _ hj).mp nj
    obtain ⟨V,hv,vx,vy⟩ := st.1.2.2.2 _ hx _ hy
    obtain ⟨a,_,av⟩ := state_point Z reg st hv
    exact ag _ hn _ hi _ hj _ _ mx my
      ⟨a,((reg.2.2 _ _).mp vx).2.2 _ av,((reg.2.2 _ _).mp vy).2.2 _ av⟩
  exact ⟨fun _ _ _ a b => (near _ _ _ a b).1,fun _ _ _ b a => (near _ _ _ a b).2⟩

include Z hw reg in
theoremₛ agrees_mean (ag : MarkAgreement_d M w T x U y)
    (pan : Panel_d pairs K H z J F) (tr : Trials_d pairs w J I L)
    (ultra : FilterZF.Maximal_d (ℳ := M) I L)
    (a : Column_d pairs w J F T x f) (b : Column_d pairs w J F U y g)
    (mr : Mean_d pairs w L f r) (ms : Mean_d pairs w L g s) :
    ValueEq_d M r s := by
  apply mean_eq Z hw tr ultra a.1 b.1 mr ms
  intro j hj
  obtain_dep ⟨P,_,ff,states⟩ := pan
  obtain_dep ⟨W,_,jw⟩ := ff.2.2 _ hj
  exact agrees_reading Z reg ag (states _ _ jw) (reading_at Z a hj jw) (reading_at Z b hj jw)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
