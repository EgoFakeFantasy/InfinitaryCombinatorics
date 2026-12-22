import Formalizations.UniversalNull.PointCharge
import Formalizations.UniversalNull.PanelTransport
import Formalizations.UniversalNull.ChangedInput

/-! A panel repeating a single ultrafilter reads each digit from that ultrafilter. The construction works for internally nonstandard grids. -/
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
open Forest Insertion Samples.Disintegration RandomInput
variable {θ χ Λ Δ Ψ Φ φ ε : M.Domain}
variable (alg : Cba_d pairs B S z)
    (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (nt : NamedCharge_d M w D R b A E o t)
    (nu : NamedCharge_d M w D R b C L c u)
variable (pan : Panel_d pairs B S z J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (st : State_d pairs B S z U)
    (one : ∀ a, M.mem a J → ent a U F)
    (hj : M.mem j J)

include hw st in
theoremₛ one_voter :
    ∃ J I H F, Panel_d pairs B S z J F ∧ Trials_d pairs w J I H ∧
      FilterZF.Maximal_d (ℳ := M) I H ∧ (∀ a, M.mem a J → ent a U F) ∧ ∃ j, M.mem j J := by
  obtainₛ J,pj := ⟪𝒫(w)⟫
  obtain_dep ⟨I,L,tr,_⟩ := cube_trials Z hw pj
  obtain_dep ⟨H,ultra,_⟩ := FilterZF.uf_extend_l Z hw tr.2.1 tr.2.2
  have trials : Trials_d pairs w J I H := ⟨tr.1,ultra.1,ultra.2.1⟩
  obtainₛ Q,pq := ⟪𝒫(B)⟫
  have hu := (pq U).mpr st.1.1
  obtainₛ F,ff,read := ⟪a ∈ J ↦ V ∈ Q | V = U⟫ using pairs
  have panel : Panel_d pairs B S z J F :=
    ⟨Q,pq,ff,fun j V jv => ((read _ _).mp jv).2.symm ▸ st⟩
  exact ⟨J,I,H,F,panel,trials,ultra,fun _ ha => (read _ _).mpr ⟨ha,rfl⟩,w,
    (pj w).mpr (fun _ h => h)⟩

theoremₛ same_read (p : Reading_d pairs w T U x r) (q : Reading_d pairs w T U x s) : r = s := by
  apply p.1.1.1.1.eq_of_pairMember_iff Z.1 q.1.1.1.1
  intro n k
  constructor
  · intro h
    have hn := p.1.1.input_mem_of_pairMember h
    have hk := p.1.1.output_mem_of_pairMember h
    exact (q.2 _ hn _ hk).mpr ((p.2 _ hn _ hk).mp h)
  intro h
  have hn := q.1.1.input_mem_of_pairMember h
  have hk := q.1.1.output_mem_of_pairMember h
  exact (p.2 _ hn _ hk).mpr ((q.2 _ hn _ hk).mp h)

include hw one hj tr ultra in
theoremₛ one_read (col : Column_d pairs w J F T x f) (mr : Mean_d pairs w H f r) :
    ∃ d, Reading_d pairs w T U x d ∧ ValueEq_d M r d := by
  have rd := reading_at Z col hj (one _ hj)
  refine ⟨_,rd,mean_constant Z hw tr ultra col.1 mr rd.1 ?_⟩
  intro a ha
  have eq := same_read Z (reading_at Z col ha (one _ ha)) rd
  exact eq ▸ voter_entry Z col.1 ha

/-- The table and its column means use exactly the indicated panel. -/
def PanelValue (Λ₀ : kpair_convention_l.Interpretation M)
    (w D R b B J F H A E o t σ : M.Domain) : Prop :=
  Charge_d Λ₀ w A E o σ ∧ ∃ T, TruthDigits_d M w D R b t A B T ∧
    ∀ x r, ent x r σ → ∃ f s, Column_d Λ₀ w J F T x f ∧
      Mean_d Λ₀ w H f s ∧ ValueEq_d M r s

include hw alg ord reg onto hb top nt pan tr ultra in
theoremₛ evaluate_panel : ∃ σ, PanelValue pairs w D R b B J F H A E o t σ := by
  obtain_dep ⟨T,tab,digits⟩ := state_digits Z ord hb top reg nt
  have out := force_digits Z ord hb top enum onto tab digits nt
  have real := state_realizations Z ord hb top reg nt digits
  obtain_dep ⟨σ,cost,cols⟩ := table_charge Z enum onto ord hw reg alg tab real pan tr ultra
  refine ⟨σ,cost,T,out,?_⟩
  intro x r xr
  obtain_dep ⟨f,col,mr⟩ := cols _ _ xr
  exact ⟨f,r,col,mr,same_digit_value Z (cost.2.1 _ _ xr).1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
