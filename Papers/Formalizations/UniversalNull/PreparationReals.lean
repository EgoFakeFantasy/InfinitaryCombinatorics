import Formalizations.UniversalNull.PreparationReading
import Formalizations.UniversalNull.SmallSubsets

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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen

include prep gen gb chk in
theoremₛ small_table (size : ∀ e, M.mem e D → card e a) (pr : prod W w B)
    (Y : (target).Domain) :
    ∃ T, M.MemberSubset T W ∧ card T a ∧
      ∀ i, M.mem i w → ((target).mem (ι i) Y ↔ ∃ p, Ω p ∧ ent i p T) := by
  obtain_dep ⟨d,hd,bd⟩ := prep.sys.located b (gen.proper b gb).1 (gen.proper b gb).2
  obtain_dep ⟨e,H,he,_,_,read⟩ := read_bits Z prep gen gb ι chk hd ⟨b,bd,gb⟩ prep.inf.2 Y
  obtainₛ X,pe := ⟪w × e⟫ using pairs
  obtainₛ T,cut := ⟪t ∈ X | t ∈ H⟫
  have sm := ZF.infinite_product_l pairs zf prep.omega prep.inf prep.inf.2 (size e he) pe
  refine ⟨T,?_,CantorMass.trans Z (inc Z fun t ht => ((cut t).mp ht).1) sm,?_⟩
  · intro t ht
    obtain_dep ⟨i,hi,p,hp,tp⟩ := (pe t).mp ((cut t).mp ht).1
    exact (pr t).mpr ⟨i,hi,p,(prep.sys.inside e he p hp).1,tp⟩
  intro i hi
  rw [read i hi]
  constructor
  · rintro ⟨p,⟨hp,gp⟩,t,tp,th⟩
    exact ⟨p,gp,t,tp,(cut t).mpr ⟨(pe t).mpr ⟨i,hi,p,hp,tp⟩,th⟩⟩
  rintro ⟨p,gp,t,tp,tt⟩
  obtain_dep ⟨x,_,q,hq,tq⟩ := (pe t).mp ((cut t).mp tt).1
  exact ⟨p,⟨(kpair_injective_l M tq tp).2 ▸ hq,gp⟩,t,tp,((cut t).mp tt).2⟩

theoremₛ read_all_tables (py : pow P w) (G A : M.Domain)
    (covers : ∀ Y, M.mem Y P → ∃ T, M.mem T A ∧
      ∀ i, M.mem i w → (M.mem i Y ↔ ∃ p, M.mem p G ∧ ent i p T)) : card P A := by
  obtainₛ f,ff,read := ⟪T ∈ A ↦ Y ∈ P | ∀ i, i ∈ Y ↔ i ∈ w ∧
    ∃ p ∈ G, entry_sat_l(i,p,T)⟫ using pairs
  case total =>
    intro T _
    obtainₛ Y,cut := ⟪i ∈ w | ∃ p ∈ G, entry_sat_l(i,p,T)⟫
    exact ⟨Y,cut⟩
  case unique =>
    exact fun _ _ Y V h g => Z.1.eq_of_same_members _ _ fun i => (h i).trans (g i).symm
  case bound =>
    exact fun _ Y _ h => (py Y).mpr fun i hi => ((h i).mp hi).1
  apply ZFC.surjection_bound_l pairs Z ff
  intro Y hy
  obtain_dep ⟨T,ht,spec⟩ := covers Y hy
  refine ⟨T,ht,(read T Y).mpr ⟨ht,?_⟩⟩
  intro i
  exact ⟨fun h => ⟨(py Y).mp hy i h,(spec i ((py Y).mp hy i h)).mp h⟩,
    fun h => (spec i h.1).mpr h.2⟩

include prep gen gb chk full inj in
theoremₛ continuum_upper (size : ∀ e, M.mem e D → card e a)
    (large : card B c) (ak : card a k) (inf : M.IsInfiniteCardinal pairs w c)
    (sc : Ground.Level_d pairs k c) {P : (target).Domain}
    (power : (target).IsPowerSetOf P (ι w)) :
    (target).CardinalLessOrEqual (pairing ez) P (ι c) := by
  obtainₛ W,pr := ⟪w × B⟫ using pairs
  obtainₛ T,pt := ⟪𝒫(W)⟫
  obtainₛ A,cut := ⟪X ∈ T | Formula.satisfies_cardinalLessOrEqual_iff(X,a)⟫ using pairs
  obtain_dep ⟨f,hf⟩ := small_subsets Z prep.omega inf sc ak
    (ZF.infinite_product_l pairs zf prep.omega inf inf.2 large pr)
    (A := A) (fun X hx => ⟨(pt X).mp ((cut X).mp hx).1,((cut X).mp hx).2⟩)
  obtain_dep ⟨G,gs,_⟩ := Generic_d.value_set_l zf prep.sys.order gen ι
    (fun x => (gval_check_map_l prep.sys.order zf gen gb ι chk x (ι x)).mpr rfl)
  refine CantorMass.trans ez (read_all_tables ez power G (ι A) ?_)
    ⟨ι f,image_injection_l ι inj full hf⟩
  intro Y _
  obtain_dep ⟨X,xw,sm,law⟩ := small_table Z prep gen gb ι chk size pr Y
  refine ⟨ι X,(full A _).mpr ⟨X,(cut X).mpr ⟨(pt X).mpr xw,sm⟩,rfl⟩,?_⟩
  intro v hv
  obtain_dep ⟨i,hi,rfl⟩ := (full w v).mp hv
  rw [law i hi]
  have edge := image_entry_iff_l ι inj full (KP.exists_pair kp) (ez).1
  constructor
  · rintro ⟨p,gp,ip⟩
    exact ⟨ι p,(gs _).mpr ⟨p,gp,rfl⟩,(edge i p X).mp ip⟩
  rintro ⟨q,gq,iq⟩
  obtain_dep ⟨p,gp,rfl⟩ := (gs q).mp gq
  exact ⟨p,gp,(edge i p X).mpr iq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
