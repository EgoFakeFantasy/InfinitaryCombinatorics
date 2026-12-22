import Formalizations.UniversalNull.VoteWindow
import Formalizations.UniversalNull.RowCode

/-! The insertion need only meet a labelled cylinder. No reference to a name for a function or to a test occurs in this condition. -/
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
open Forest RandomInput Insertion
variable (ord : Cond_order_d M e J e) (vote : VotingName Z e J w P μ H δ s h ord)
    (os : Cond_order_d M s R s)
variable (coh : CoherentAt M e J μ P s R)
    (down : ∀ p q, M.mem p s → M.mem q s → ent p q R →
      ∀ n, M.mem n w → RowBit_d M H δ n q → RowBit_d M H δ n p)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate LabelOverlap_d / labelOverlap_m (w P μ s I R u e J k d V p A L C G) in M using I₀ :=
  ⟪∀ m ∈ w, ∀ a ∈ P, ∀ z ∈ e, ∀ x ∈ C, ∀ y, entry_sat_l(x,y,G) →
    onTube_sat_l(w,P,k,m,a,d,V,p,A,L,x) →
    ∀ q q', entry_sat_l(q,q',I) → ∀ l ∈ u,
      entry_sat_l(l,z,R) → entry_sat_l(l,q',R) → entry_sat_l(l,y,R) →
      ∃ b ∈ P, CantorMass.agree_sat_l(m,a,b) ∧
        ∃ r ∈ s, entry_sat_l(r,q,R) ∧ ∃ z' ∈ e, entry_sat_l(z',z,J) ∧ atLabel_sat_l(μ,b,r,z')⟫

variable (M : Structure.{u}) in
set_predicate SerialCopy_d / serialCopy_m (s R I F) in M :=
  ⟪(∀ p q, entry_sat_l(p,q,I) → ∃ j, entry_sat_l(p,j,F) ∧ entry_sat_l(q,j,F)) ∧
    ∀ p ∈ s, ∀ q ∈ s, ∀ a b, entry_sat_l(p,a,I) → entry_sat_l(q,b,I) →
      entry_sat_l(p,q,R) → entry_sat_l(a,b,R)⟫

include py ord vote os coh down in
theoremₛ votes_track (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (same : SameRow_d M w F H δ s i t) (copy : M.IsSetBijectionFromTo pairs I s t)
    (serial : SerialCopy_d M s R I F)
    (meet : LabelOverlap_d pairs w P μ s I R u e J k d V p A L C G) :
    Tracks_d pairs w P H i t R u e J h k d V p A L C G := by
  intro n hn m hm a ha b hb z hz v win x hx y xy tube q' hq' l hl lz lq ly
  obtain_dep ⟨q,hq,qq⟩ := copy.2 _ hq'
  obtain_dep ⟨c,hc,ag,r,hr,rq,z',hz',le,hit⟩ :=
    meet m hm a ha z hz x hx y xy tube _ _ qq _ hl lz lq ly
  obtain_dep ⟨r',hr',below,val⟩ :=
    vote_window Z py ord vote os coh down enum onto hb hz hn win hc ag hr hz' le hit
  obtain_dep ⟨a',ha',ra⟩ := copy.1.1.2.2 _ hr'
  obtain_dep ⟨j,rj,aj⟩ := serial.1 _ _ ra
  exact ⟨a',ha',serial.2 _ hr' _ hq _ _ ra qq (os.trans _ _ _ hr' hr hq below rq),
    (same _ hr' _ ha' j rj aj n hn).symm.trans val⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
