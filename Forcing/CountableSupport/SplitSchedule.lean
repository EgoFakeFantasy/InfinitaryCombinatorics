import SplitReadSeed
import RequestGraph

/-! One internal schedule for masterhood and splitting. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

variable (M : Structure.{u}) in
private set_predicate BitTest_d / bitTest_m (ω b X u r) in M :=
  ⟪∃ H i, kpair_sat_l(u,H,i) ∧ bothBits_sat_l(ω,b,H,X,i,r)⟫

def SplitDemand (M : Structure.{u}) (ω b D V N P X Y : M.Domain) : Prop :=
  (M.mem Y N ∧ Dense_set_d M D V D Y) ∨
    ∃ H, M.mem H P ∧ M.mem H N ∧ OpenRows_d M ω D V H ∧ ∃ i, M.mem i ω ∧
      ∀ r, M.mem r Y ↔ M.mem r D ∧ BothBits_d M ω b H X i r

/-- Interleave the dense sets of the hull with the two-colour tests.
The latter need not belong to the hull because X need not belong to it. -/
theoremₛ split_schedule (hw : M.IsOmega ω) (small : M.CardinalLessOrEqual pairs N ω)
    (dn : M.mem D N) (O : Cond_order_d M D V D) (b P X : M.Domain) :
    ∃ E W, M.IsSetFunctionFromTo pairs E ω W ∧
      (∀ i Y, Entry_d M i Y E → SplitDemand M ω b D V N P X Y) ∧
      (∀ Y, M.mem Y N → Dense_set_d M D V D Y → ∃ i, M.mem i ω ∧ Entry_d M i Y E) ∧
      ∀ H, M.mem H P → M.mem H N → OpenRows_d M ω D V H → ∀ i, M.mem i ω →
        ∃ j Y, M.mem j ω ∧ Entry_d M j Y E ∧
          ∀ r, M.mem r Y ↔ M.mem r D ∧ BothBits_d M ω b H X i r := by
  obtainₛ G,cut := ⟪Y ∈ N | dense_set_sat_l(D,V,D,Y)⟫
  obtainₛ C,tables := ⟪H ∈ N | H ∈ P ∧ openRows_sat_l(ω,D,V,H)⟫
  obtainₛ A,prod := ⟪C × ω⟫ using pairs
  have cap {S} (sub : M.MemberSubset S N) : M.CardinalLessOrEqual pairs S ω := by
    obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection zf pairs sub
    obtain_dep ⟨g,hg⟩ := small
    exact ZF.exists_compositionInjection zf pairs hf hg
  have count := ZF.countable_product_l pairs zf hw
    (cap (show M.MemberSubset C N from fun H h => ((tables H).mp h).1))
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) prod
  let ρ := (((Definable.nilEnv ω).push ω).push b).push X
  let φ : BinarySchema 3 := {
    code := closedₛ bitTest_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel u r : φ.denote ρ u r ↔ BitTest_d M ω b X u r :=
    readₛ bitTest_sat_l M Z.1 ((ρ.push u).push r)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,L,fn,law⟩ := request_graph Z φ ρ A D _ rel
  obtainₛ Q,ran := ⟪ranₛ(f)⟫
  have eqn {u H i Y} (ui : KPair_d M u H i) (uy : Entry_d M u Y f) (r) :
      M.mem r Y ↔ M.mem r D ∧ BothBits_d M ω b H X i r := by
    refine (law u Y uy r).trans (and_congr Iff.rfl ⟨?_,fun h => ⟨H,i,ui,h⟩⟩)
    rintro ⟨H',i',ui',h⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ui ui'
    exact h
  obtain_dep ⟨W,join⟩ := KP.exists_unionOfTwo kp G Q
  obtain_dep ⟨g,hg⟩ := ZF.countable_union_two_l pairs zf hw
    (cap (fun Y h => ((cut Y).mp h).1)) (small_range Z (hw.isOrdinal kp) count fn.1 fn.2.1 ran) join
  have self : Dense_set_d M D V D D := by
    refine ⟨fun r h => ⟨h,fun eq => KP.mem_irrefl_d kp D (eq ▸ h)⟩,fun r h ne => ?_⟩
    exact ⟨r,below_refl_l O h ne,h⟩
  obtain_dep ⟨E,seq,cover⟩ := ZF.injection_retract_l pairs zf hg (fun _ h => h)
    ((join D).mpr (.inl ((cut D).mpr ⟨dn,self⟩)))
  have surj Y (hy : M.mem Y W) : ∃ i, M.mem i ω ∧ Entry_d M i Y E := by
    obtain_dep ⟨i,hi,yi⟩ := hg.1.2.2 Y hy
    exact ⟨i,hi,cover Y i yi⟩
  refine ⟨E,W,seq,?_,fun Y yn dense => surj Y ((join Y).mpr (.inl ((cut Y).mpr ⟨yn,dense⟩))),?_⟩
  · intro j Y jy
    rcases (join Y).mp (seq.output_mem_of_pairMember jy) with h | h
    · exact .inl ((cut Y).mp h)
    obtain_dep ⟨u,uy⟩ := (ran Y).mp h
    obtain_dep ⟨H,hc,i,hi,ui⟩ := (prod u).mp (fn.input_mem_of_pairMember uy)
    obtain ⟨hn,hp,openH⟩ := (tables H).mp hc
    exact .inr ⟨H,hp,hn,openH,i,hi,eqn ui uy⟩
  intro H hp hn openH i hi
  obtain_dep ⟨u,ui⟩ := (pairs).total H i
  obtain_dep ⟨Y,_,uy⟩ := fn.2.2 u ((prod u).mpr ⟨H,(tables H).mpr ⟨hn,hp,openH⟩,i,hi,ui⟩)
  obtain_dep ⟨j,hj,jy⟩ := surj Y ((join Y).mpr (.inr ((ran Y).mpr ⟨u,uy⟩)))
  exact ⟨j,Y,hj,jy,eqn ui uy⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
