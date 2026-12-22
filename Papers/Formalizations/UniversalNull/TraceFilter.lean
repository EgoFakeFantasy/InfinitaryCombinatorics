import Formalizations.UniversalNull.TraceEscape

/-! Recover a full random generic filter in the smaller model from a real escaping its open null tests. -/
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
open Forest Insertion Samples
open RandomInput Prefix
variable (random : Full_d pairs w P D V)
    {M' : Structure.{u}} (Z' : M'.Models ZFC) (ι : M.Domain → M'.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, M'.mem y (ι x) ↔ ∃ t, M.mem t x ∧ ι t = y)
    (nat : M'.IsOmega (ι w)) {P' x' r' : M'.Domain} (py' : M'.IsPowerSetOf P' (ι w))
local_alias "tar" => kpair_interpretation_l M' Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "mem" => image_member_l ι inj all
local_alias "traceAt" => fun K => InTree_d M' (ι w) (ι K) x'

def TracedFilter (w P D : M.Domain) (x' : M'.Domain) (s : M.Domain) :=
  M.mem s D ∧ ∃ K, Closed_d M w P K ∧ M.MemberSubset K s ∧ InTree_d M' (ι w) (ι K) x'

variable (safe : EscapesTests Z ι w P x')
local_alias "traced" => TracedFilter ι w P D x'

include inj all in
theoremₛ traces_near (h : traceAt K) (h' : traceAt L) : ¬ Apart_d M w K L := by
  rintro ⟨n,hn,far⟩
  obtain_dep ⟨a,ak,xa⟩ := h _ ((mem).mpr hn)
  obtain_dep ⟨b,bl,xb⟩ := h' _ ((mem).mpr hn)
  obtain_dep ⟨i,ik,rfl⟩ := (all _ _).mp ak
  obtain_dep ⟨j,jl,rfl⟩ := (all _ _).mp bl
  exact far _ ik _ jl ((old_agree ι inj all).mp (link (CantorMass.flip xa) xb))

include hw py random Z' inj all nat safe in
theoremₛ trace_below (gs : traced s)
    (dense : Dense_d M D V D (fun r => M.mem r I) s) :
    ∃ r, traced r ∧ M.mem r I := by
  obtain_dep ⟨hs,K,ck,ks,hit⟩ := gs
  have le := random.2.1.2.2.2.1
  obtainₛ J,cut := ⟪a ∈ D | RandomInput.apart_sat_l(w,a,K) ∨ ∃ r ∈ I, r ∈ D ∧ a ⊆ r⟫
  have den : ∀ a, M.mem a D → ∃ t, Below_d M D V D t a ∧ M.mem t J := by
    intro a ha
    obtain_dep ⟨y,hy,ya,hk|apart⟩ := decide_closed Z hw random ck ha
    · have ys := (le _ hy _ hs).mpr (fun x h => ks x (hk x h))
      obtain_dep ⟨r,ry,ri⟩ := dense y ⟨hy,proper Z hy,ys⟩
      exact ⟨r,below_trans_l random.2.2.1 ha ry ⟨hy,proper Z hy,ya⟩,
        (cut _).mpr ⟨ry.1,.inr ⟨r,ri,ry.1,fun _ h => h⟩⟩⟩
    exact ⟨y,⟨hy,proper Z hy,ya⟩,(cut _).mpr ⟨hy,.inl apart⟩⟩
  have down : ∀ a, M.mem a J → ∀ r, Below_d M D V D r a → M.mem r J := by
    intro a aj r ra
    obtain ⟨ha,h⟩ := (cut _).mp aj
    have sub := (le _ ra.1 _ ha).mp ra.2.2
    refine (cut _).mpr ⟨ra.1,?_⟩
    rcases h with ⟨n,hn,far⟩|⟨j,ji,jd,aj⟩
    · exact .inl ⟨n,hn,fun _ x => far _ (sub _ x)⟩
    exact .inr ⟨j,ji,jd,fun _ x => aj _ (sub _ x)⟩
  obtain_dep ⟨L,lj,cl,hl⟩ := escapes_dense Z hw py random Z' ι inj all nat safe den down
  obtain_dep ⟨r,ri,hr,lr⟩ := ((cut _).mp lj).2.resolve_left (traces_near ι inj all hl hit)
  exact ⟨r,⟨hr,L,cl,lr,hl⟩,ri⟩

include hw py random Z' inj all nat safe in
theoremₛ trace_generic : Generic_d M D V D traced := by
  have le := random.2.1.2.2.2.1
  refine ⟨fun _ h => ⟨h.1,proper Z h.1⟩,?_,?_,?_,fun _ gs _ =>
    trace_below Z hw py random Z' ι inj all nat safe gs⟩
  · obtain_dep ⟨K,hk,ck,trace⟩ := escapes_dense Z hw py random Z' ι inj all nat safe
      (I := D) (fun s hs => ⟨s,below_refl_l random.2.2.1 hs (proper Z hs),hs⟩)
      (fun _ _ _ h => h.1)
    exact ⟨K,hk,K,ck,fun _ h => h,trace⟩
  · rintro s t ⟨hs,K,ck,ks,hit⟩ ht st
    exact ⟨ht,K,ck,fun _ h => (le _ hs _ ht).mp st _ (ks _ h),hit⟩
  rintro s t gs ⟨ht,K,ck,kt,hit⟩
  obtainₛ I,cut := ⟪a ∈ D | a ⊆ s ∧ (a ⊆ K ∨ RandomInput.apart_sat_l(w,a,K))⟫
  obtain_dep ⟨r,gr,ri⟩ := trace_below Z hw py random Z' ι inj all nat safe gs (I := I) (by
    intro y ys
    obtain_dep ⟨a,ha,ay,alt⟩ := decide_closed Z hw random ck ys.1
    have as' := random.2.2.1.trans _ _ _ ha ys.1 gs.1 ay ys.2.2
    exact ⟨a,⟨ha,proper Z ha,ay⟩,(cut _).mpr ⟨ha,(le _ ha _ gs.1).mp as',alt⟩⟩)
  obtain_dep ⟨hr,rs,rk|apart⟩ := (cut _).mp ri
  · exact ⟨r,gr,(le _ hr _ gs.1).mpr rs,(le _ hr _ ht).mpr (fun _ h => kt _ (rk _ h))⟩
  obtain_dep ⟨_,L,_,lr,hl⟩ := gr
  obtain_dep ⟨n,hn,far⟩ := apart
  exact (traces_near ι inj all hl hit ⟨n,hn,fun _ h => far _ (lr _ h)⟩).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
