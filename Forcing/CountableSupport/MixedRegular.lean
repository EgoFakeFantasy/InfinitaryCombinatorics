import ConeCover
import HullTargets

/-! Keep the regularity of every comparison cardinal inside each prefix of the mixed iteration. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
variable (O : order D V D) (gen : Generic_d M D V D Ω) (gb : Ω b)
    (e : M.Domain → (large).Domain) (chk : ∀ v u, Check_d M b v u → Qval_d M D V D Ω u (e v))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e) (ez : (large).Models ZFC)
include O gen gb chk full inj ez

/-- Use the ccc covering theorem at the *cofinality*, with no size
restriction on the forcing or regularity requirement on the height. -/
theoremₛ keep_cf (hw : M.IsOmega w) (cc : Ccc_d M pairs w D V D)
    (cf : M.IsCofinality pairs κ γ) (lt : M.mem w κ) :
    (large).IsCofinality (pairing ez) (e κ) (e γ) := by
  have zn := ZFC.models_zf_l ez
  have k : M.IsInfiniteCardinal pairs w κ :=
    ⟨cf.1,ZF.exists_inclusionInjection zf pairs (cf.1.1.transitive.memberSubset lt)⟩
  have card' := (ccc_infinite_cardinal_l O Z gen hw cc k gb e inj full chk).1
  obtain_dep ⟨f,seq⟩ := cf.2.1
  refine ⟨card',⟨e f,image_cofinal_sequence_l zf zn e inj full seq⟩,?_⟩
  rintro δ₀ ⟨g,co⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP zn) card'.1 co.isIncreasing.1.1.1 with eq | up | down
  · exact Or.inl eq
  · exact Or.inr up
  obtain ⟨δ,hd,rfl⟩ := (full κ _).mp down
  obtain_dep ⟨A,ran⟩ := ZF.exists_range_of_setFunction zn (pairing ez)
    co.isSetFunctionFromTo.1 co.isSetFunctionFromTo.2.1
  have cofinal := co.range_isCofinalSubset ez.1 ran
  have sz := small_range ez (card'.1.mem down) (reflexive_size ez (e δ))
    co.isSetFunctionFromTo.1 co.isSetFunctionFromTo.2.1 ran
  obtain_dep ⟨ν,Y,hv,sub,size,hit⟩ := Cones.cover Z O gen e inj full chk ez gb hw
    cf.1.1 ⟨ZF.omega_cardinal_l pairs zf hw,reflexive_size Z w⟩ lt cc hd cofinal.2.1 sz
  obtain_dep ⟨a,ha,bound⟩ := (ZF.small_subset_bounded_l pairs zf cf sub hv size).exists_bound
  obtain_dep ⟨y,hy,gt⟩ := (cofinal.2.2 (e a)).mp ((image_member_l e inj full).mpr ha)
  obtain ⟨z,hz,rfl⟩ := (full Y _).mp (hit y hy)
  have az := (image_member_l e inj full).mp gt
  exfalso
  rcases bound z hz with eq | za
  · exact KP.mem_irrefl_d kp a (eq ▸ az)
  exact KP.mem_irrefl_d kp a ((seq.1.1.mem ha).transitive z za a az)

theoremₛ keep (hw : M.IsOmega w) (cc : Ccc_d M pairs w D V D) (tar : Target_d pairs w κ) :
    Target_d (pairing ez) (e w) (e κ) :=
  ⟨keep_cf Z O gen gb e chk full inj ez hw cc tar.1 tar.2,(image_member_l e inj full).mpr tar.2⟩

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
