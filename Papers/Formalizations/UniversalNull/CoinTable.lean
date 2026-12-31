import Formalizations.UniversalNull.ExhaustiveMarginal
import Formalizations.UniversalNull.MissingCover

/-! Read Borel probabilities on the full random algebra. The vanishing criterion coincides with the open cover definition of null. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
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
variable (hw : M.IsOmega w) (py : pow P w)
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh
local_alias "val" => UnitReal_d pairs w
local_alias "bor" => Borel_d pairs w P
open RandomInput Samples.Disintegration
variable (rand : Full_d pairs w P D V) (reg : Forest.Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z)
    (pg : Probability_d pairs w B S z g) (exh : Exhaustive_d pairs w B S z g)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate CoinTable_d / coinTable_m (w P D g μ) in M using I₀ :=
  ⟪∀ X r, entry_sat_l(X,r,μ) ↔ borel_sat_l(w,P,X) ∧
    ∃ a, RandomInput.represents_sat_l(w,P,D,X,a) ∧ entry_sat_l(a,r,g)⟫

include pg in
theoremₛ coin_table (P D : M.Domain) : ∃ μ, CoinTable_d pairs w P D g μ := by
  obtain ⟨T,_,fg⟩ := pg.1
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ W,un := ⟪Q ∪ T⟫
  obtainₛ μ,graph,read := ⟪X,r ∈ W | borel_sat_l(w,P,X) ∧
    ∃ a, RandomInput.represents_sat_l(w,P,D,X,a) ∧ entry_sat_l(a,r,g)⟫ using pairs
  refine ⟨μ,fun X r => (read _ _).trans ⟨fun h => h.2.2,?_⟩⟩
  rintro ⟨b,a,rep,ar⟩
  exact ⟨(un _).mpr (.inl ((pq _).mpr b.1)),(un _).mpr (.inr (fg.output_mem_of_pairMember ar)),
    b,a,rep,ar⟩

variable (tab : CoinTable_d pairs w P D g μ)

include hw rand reg pg tab in
theoremₛ coin_entry (bx : bor X) : ∃ r, ent X r μ := by
  obtain ⟨a,op,xa⟩ := event_of_meas Z hw rand (measurable Z hw rand.2.1.1 bx)
  obtain ⟨_,_,fg⟩ := pg.1
  obtain ⟨r,_,ar⟩ := fg.2.2 a ((reg.1 _).mpr op)
  exact ⟨r,(tab _ _).mpr ⟨bx,a,xa,ar⟩⟩

include Z in
theoremₛ same_event (xa : Represents_d pairs w P D X a) (xb : Represents_d pairs w P D X b) :
    a = b := Z.1.eq_of_same_members _ _ fun Y => (xa _).trans (xb _).symm

include hw rand reg in
theoremₛ empty_event (bx : bor X) (xa : Represents_d pairs w P D X a) :
    a = z ↔ CantorMass.Null_d pairs w P X := by
  constructor
  · rintro rfl
    by_contra non
    exact reg.2.1 X ((xa X).mpr ⟨(rand.1 X).mpr ⟨measurable Z hw rand.2.1.1 bx,non⟩,
      almost_incl Z hw P (fun _ h => h)⟩)
  intro null
  apply Z.1.eq_of_same_members
  intro Y
  refine ⟨fun ya => ?_,fun yz => (reg.2.1 Y yz).elim⟩
  obtain ⟨yd,yx⟩ := (xa _).mp ya
  obtain ⟨my,pos⟩ := (rand.1 _).mp yd
  obtain ⟨o,empty,_⟩ := hw.1.1
  have xo : Almost_d pairs w P X o :=
    (almost_null Z bx.1 (A := X) (fun _ => ⟨fun h => ⟨h,empty _⟩,And.left⟩)).mpr null
  have yo := almost_trans Z hw rand.2.1.1 yx xo
  exact (pos ((almost_null Z my.1 (A := Y) (fun _ => ⟨fun h => ⟨h,empty _⟩,And.left⟩)).mp yo)).elim

include hw rand reg pg tab in
theoremₛ coin_zero (xr : ent X r μ) :
    ¬ NonzeroValue_d M r ↔ CantorMass.Null_d pairs w P X := by
  obtain ⟨bx,a,xa,ar⟩ := (tab _ _).mp xr
  rw [← empty_event Z hw rand reg bx xa]
  exact ⟨fun h => Classical.byContradiction fun n => h ((pg.2.1 _ _ ar).2.2.2 n),
    fun e ⟨n,k,nk,i,ik⟩ => (pg.2.1 _ _ ar).2.1 e _ _ nk _ ik⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
