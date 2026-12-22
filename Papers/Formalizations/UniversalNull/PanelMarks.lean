import Formalizations.UniversalNull.OneVoter

/-! Constant ultrafilter panels detect disagreement on any pair of overlapping Boolean digit values. -/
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

include hw alg ord reg in
theoremₛ voter_on_overlap (hx : M.mem X B) (hy : M.mem Y B)
    (meet : ∃ p, M.mem p X ∧ M.mem p Y) :
    ∃ U, State_d pairs B S z U ∧ M.mem X U ∧ M.mem Y U := by
  obtain_dep ⟨p,px,py⟩ := meet
  have hp := (((reg.1 _).mp hx).1 _ px).1
  obtain_dep ⟨W,op,pw,min⟩ := ropen_condition_l zf ord hp (proper Z hp)
  have hw' := (reg.1 _).mpr op
  obtain_dep ⟨U,st,wu⟩ := state_through Z hw ((boolean_iff Z).mpr alg.toBoolean_d).1 hw'
    (fun eq => reg.2.1 p (eq ▸ pw))
  exact ⟨U,st,st.2.1 _ wu _ hx ((reg.2.2 _ _).mpr ⟨hw',hx,min _ ((reg.1 _).mp hx) px⟩),
    st.2.1 _ wu _ hy ((reg.2.2 _ _).mpr ⟨hw',hy,min _ ((reg.1 _).mp hy) py⟩)⟩

include ord reg onto hb top nt st in
theoremₛ recorded_digit (hx : M.mem x A)
    (d₀ : TruthDigits_d M w D R b t A B T) (d₁ : TruthDigits_d M w D R b t A B Q)
    (hn : M.mem n w) (hi : M.mem i w) (m : Mark_d M T x n i X) (xu : M.mem X U)
    (rd : Reading_d pairs w Q U x r) : ent n i r := by
  obtain_dep ⟨k,hk,nk⟩ := rd.1.1.2.2 _ hn
  obtain_dep ⟨Y,yu,my⟩ := (rd.2 _ hn _ hk).mp nk
  obtain_dep ⟨Γ,gs,hit,live⟩ := two_hits Z enum onto ord reg st xu yu
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gs (gs.upward _ _ gp hb (top _ (gs.proper _ gp).1))
  obtain_dep ⟨v,vv⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  obtain_dep ⟨a,xa,ni⟩ := (read_true_digit Z ord gs hb top d₀ e chk inj full vv hx hn hi m).mpr hit
  obtain_dep ⟨d,xd,nk'⟩ := (read_true_digit Z ord gs hb top d₁ e chk inj full vv hx hn hk my).mpr live
  have price := read_charge Z ord gs hb top e chk nt vv
  obtain rfl := price.1.choose_spec.2.1.2 _ _ _ xa xd
  exact (inj ((price.2.1 _ _ xa).1.1.1.2 _ _ _ nk' ni)) ▸ nk

include hw tr ultra one hj in
theoremₛ panel_read (panel : PanelValue pairs w D R b B J F H A E o t σ) (xr : ent x r σ) :
    ∃ Q d, TruthDigits_d M w D R b t A B Q ∧ Reading_d pairs w Q U x d ∧ ValueEq_d M r d := by
  obtain_dep ⟨cost,Q,truth,mix⟩ := panel
  obtain_dep ⟨f,s,col,mr,rs⟩ := mix _ _ xr
  obtain_dep ⟨d,rd,sd⟩ := one_read Z hw tr ultra one hj col mr
  exact ⟨Q,d,truth,rd,eq_chain Z hw (cost.2.1 _ _ xr).1 (mean_real Z hw tr col.1 mr) rd.1 rs sd⟩

def ComparePanels (Λ₀ : kpair_convention_l.Interpretation M)
    (w D R b B S z A E o t C L c u x y : M.Domain) :=
  ∀ U, State_d Λ₀ B S z U → ∀ J I H F, Panel_d Λ₀ B S z J F → Trials_d Λ₀ w J I H →
    FilterZF.Maximal_d (ℳ := M) I H → (∀ a, M.mem a J → ent a U F) →
    ∃ σ τ r s, PanelValue Λ₀ w D R b B J F H A E o t σ ∧
      PanelValue Λ₀ w D R b B J F H C L c u τ ∧ ent x r σ ∧ ent y s τ ∧ ValueEq_d M r s

include hw alg ord reg onto hb top nt nu in
theoremₛ compare_marks (hx : M.mem x A) (hy : M.mem y C)
    (d₀ : TruthDigits_d M w D R b t A B T) (d₁ : TruthDigits_d M w D R b u C B Q)
    (check : ComparePanels pairs w D R b B S z A E o t C L c u x y) :
    MarkAgreement_d M w T x Q y := by
  intro n hn i hi k hk X Y mx my meet
  obtain_dep ⟨U,st,xu,yu⟩ := voter_on_overlap Z hw alg ord reg
    (mark_mem d₀.1 hx hn hi mx) (mark_mem d₁.1 hy hn hk my) meet
  obtain_dep ⟨J,I,H,F,pan,tr,ultra,one,j,hj⟩ := one_voter Z hw st
  obtain_dep ⟨σ,τ,r,s,p₀,p₁,xr,ys,rs⟩ := check _ st _ _ _ _ pan tr ultra one
  obtain_dep ⟨T',r',truth,rd,rr⟩ := panel_read Z hw tr ultra one hj p₀ xr
  obtain_dep ⟨Q',s',other,sd,ss⟩ := panel_read Z hw tr ultra one hj p₁ ys
  have ni := recorded_digit Z ord reg enum onto hb top nt st hx d₀ truth hn hi mx xu rd
  have nk := recorded_digit Z ord reg enum onto hb top nu st hy d₁ other hn hk my yu sd
  have hr := (p₀.1.2.1 _ _ xr).1
  have hs := (p₁.1.2.1 _ _ ys).1
  have eq := eq_chain Z hw rd.1 hs sd.1 (eq_chain Z hw rd.1 hr hs ⟨rr.2,rr.1⟩ rs) ss
  exact ⟨eq.1 _ _ _ ni nk,eq.2 _ _ _ nk ni⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
