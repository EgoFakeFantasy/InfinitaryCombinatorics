import Formalizations.UniversalNull.CoinTable
import Formalizations.UniversalNull.CutsGenerate
import Formalizations.UniversalNull.EventOperations
import Formalizations.UniversalNull.ExhaustiveContinuity

/-! Countable unions represent suprema in the full random algebra by the existing countable union theorem modulo null sets. -/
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

include hw rand reg in
theoremₛ coin_sup (cnt : card F w) (un : M.IsUnionOf U F)
    (all : ∀ X, M.mem X F → bor X) (wb : M.mem W B) (uw : Represents_d pairs w P D U W)
    (read : ∀ a, M.mem a I ↔ M.mem a B ∧ ∃ X, M.mem X F ∧ Represents_d pairs w P D X a) :
    BooleanZF.Bsup_d pairs B S I W := by
  have py := rand.2.1.1
  have mu := measurable Z hw py (borel_union Z cnt all un)
  refine ⟨wb,?_,?_⟩
  · intro a ai
    obtain ⟨ab,X,xf,xa⟩ := (read _).mp ai
    apply (event_le Z hw rand reg ab wb (measurable Z hw py (all _ xf)) xa uw).mpr
    exact almost_incl Z hw P fun x h => (un _).mpr ⟨X,xf,h⟩
  intro v vb upper
  obtain ⟨Y,_,yv⟩ := open_represents Z hw rand ((reg.1 _).mp vb)
  apply (event_le Z hw rand reg wb vb mu uw yv).mpr
  refine almost_union Z hw py cnt (fun X xf => (all _ xf).1) un ?_
  intro X xf
  have mx := measurable Z hw py (all _ xf)
  obtain ⟨a,op,xa⟩ := event_of_meas Z hw rand mx
  have ab := (reg.1 _).mpr op
  exact (event_le Z hw rand reg ab vb mx xa yv).mp (upper a ((read _).mpr ⟨ab,X,xf,xa⟩))

variable (tab : CoinTable_d pairs w P D g μ)

include hw rand reg alg pg exh tab in
theoremₛ coin_continuous (cnt : card F w) (rise : Rising_d M F) (un : M.IsUnionOf U F)
    (ur : ent U r μ) (ht : val t)
    (upper : ∀ X, M.mem X F → ∃ s, ent X s μ ∧ ValueLE_d M s t) : ValueLE_d M r t := by
  obtain ⟨_,W,uw,wr⟩ := (tab _ _).mp ur
  obtain ⟨_,_,fg⟩ := pg.1
  obtainₛ I,read := ⟪a ∈ B | ∃ X ∈ F, RandomInput.represents_sat_l(w,P,D,X,a)⟫ using pairs
  have all : ∀ X, M.mem X F → bor X := by
    intro X xf
    obtain ⟨_,xs,_⟩ := upper _ xf
    exact ((tab _ _).mp xs).1
  have sup := coin_sup Z hw rand reg cnt un all (fg.input_mem_of_pairMember wr) uw read
  refine charge_continuous Z hw alg pg exh (fun _ h => ((read _).mp h).1) sup ?_ wr ht ?_
  · intro a ai b bi
    obtain ⟨ab,X,xf,xa⟩ := (read _).mp ai
    obtain ⟨bb,Y,yf,yb⟩ := (read _).mp bi
    obtain ⟨T,tf,xt,yt⟩ := rise.2 _ xf _ yf
    have py := rand.2.1.1
    obtain ⟨c,op,tc⟩ := event_of_meas Z hw rand (measurable Z hw py (all _ tf))
    have cb := (reg.1 _).mpr op
    exact ⟨c,(read _).mpr ⟨cb,T,tf,tc⟩,
      (event_le Z hw rand reg ab cb (measurable Z hw py (all _ xf)) xa tc).mpr (almost_incl Z hw P xt),
      (event_le Z hw rand reg bb cb (measurable Z hw py (all _ yf)) yb tc).mpr (almost_incl Z hw P yt)⟩
  intro a ai
  obtain ⟨_,X,xf,xa⟩ := (read _).mp ai
  obtain ⟨s,xs,le⟩ := upper X xf
  obtain ⟨_,b,xb,bs⟩ := (tab _ _).mp xs
  exact ⟨s,same_event Z xb xa ▸ bs,le⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
