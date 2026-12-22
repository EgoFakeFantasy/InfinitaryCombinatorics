import Formalizations.UniversalNull.TraceFilter

/-! Every point following a generic filter escapes all old families of open tests with arbitrarily small members. -/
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

def Follows (w : M.Domain) (Ω : M.Domain → Prop) (x' : M'.Domain) :=
  ∀ K, Ω K → InTree_d M' (ι w) (ι K) x'

variable {Ω : M.Domain → Prop} (gs : Generic_d M D V D Ω) (track : Follows ι w Ω x')

include inj all in
theoremₛ filter_follows : Follows ι w (TracedFilter ι w P D x') x' := by
  rintro s ⟨_,K,_,ks,hit⟩ n hn
  obtain_dep ⟨y,yk,xy⟩ := hit n hn
  obtain_dep ⟨a,ak,rfl⟩ := (all K _).mp yk
  exact ⟨ι a,(mem).mpr (ks _ ak),xy⟩

include hw random inj all gs track in
theoremₛ reads_closed (ck : Closed_d M w P K) : Ω K ↔ traceAt K := by
  refine ⟨track K,?_⟩
  intro hit
  rcases generic_closed Z hw random gs ck with ok|⟨Y,gy,away⟩
  · exact ok
  exact (traces_near ι inj all (track _ gy) hit away).elim

include hw py random in
theoremₛ escapes_open_dense
    (test : ∀ i, M.mem i w → ∃ U, M.mem U H ∧ Error_d pairs w P i U)
    (hs : M.mem s D) :
    ∃ r U, Below_d M D V D r s ∧ M.mem U H ∧ ∀ y, M.mem y r → ¬ M.mem y U := by
  obtain ⟨ms,pos⟩ := (random.1 _).mp hs
  apply Classical.byContradiction
  intro none
  refine pos ⟨ms.1,?_⟩
  intro i hi
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨U,hu,err⟩ := test _ hj
  obtainₛ Y,cut := ⟪x ∈ s | x ∉ U⟫
  have my := meas_diff Z hw py ms (meas_open Z hw py err.1) cut
  have small : Null_d pairs w P Y := by
    apply Classical.byContradiction
    intro large
    have yd := (random.1 _).mpr ⟨my,large⟩
    exact none ⟨Y,U,⟨yd,proper Z yd,(random.2.1.2.2.2.1 _ yd _ hs).mpr
      (fun _ h => ((cut _).mp h).1)⟩,hu,fun _ h => ((cut _).mp h).2⟩
  obtain_dep ⟨V,op,light,hit⟩ := small.2 _ hj
  obtain_dep ⟨W,ew,un⟩ := error_add Z hw py hj sj.predecessor_mem err ⟨op,light⟩
  refine ⟨W,ew.1,ew.2,?_⟩
  intro x hx
  apply (un _).mpr
  by_cases xu : M.mem x U
  · exact .inl xu
  exact .inr (hit _ ((cut _).mpr ⟨hx,xu⟩))

include hw py random inj all gs track in
theoremₛ point_escapes : EscapesTests Z ι w P x' := by
  intro H test
  obtainₛ J,cut := ⟪a ∈ D | ∃ U ∈ H, ∀ y ∈ a, y ∉ U⟫
  obtain_dep ⟨s,gs'⟩ := gs.inhabited
  obtain_dep ⟨r,gr,rj⟩ := gs.meets _ gs' J (by
    intro v vs
    obtain_dep ⟨r,U,rv,uh,miss⟩ := escapes_open_dense Z hw py random test vs.1
    exact ⟨r,rv,(cut _).mpr ⟨rv.1,U,uh,miss⟩⟩)
  obtain_dep ⟨hr,U,uh,miss⟩ := (cut _).mp rj
  refine ⟨U,uh,?_⟩
  rintro ⟨n,hn,inside⟩
  obtain_dep ⟨y,yr,xy⟩ := track r gr n hn
  obtain_dep ⟨a,ar,rfl⟩ := (all _ _).mp yr
  exact miss a ar ((mem).mp (inside _ ((mem).mpr (((random.1 _).mp hr).1.1 a ar)) xy))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
