import Formalizations.UniversalNull.PreparationStage
import QuotientBits

/-! Reading a small name in one old top. The generic may live over a
nonstandard ground. The binary decision table is an actual ground set. -/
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

structure Prepared (I : kpair_convention_l.Interpretation M)
    (w a B R D S : M.Domain) : Prop where
  sys : Fibres M B R B D S
  omega : M.IsOmega w
  inf : M.IsInfiniteCardinal I w a
  unc : ¬ M.CardinalLessOrEqual I a w
  ccc : ∀ e, M.mem e D → Ccc_d M I w e R B
  play : ∀ e, M.mem e D → ∃ H, Strategy_d I D S e a H

variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen

include prep gen in
theoremₛ read_small (hd : M.mem d D) (hit : ∃ p, M.mem p d ∧ Ω p)
    (small : card I a) (U : M.Domain)
    (down : ∀ i, M.mem i I → Lower_d M B R B (fun p => ent i p U)) :
    ∃ e, M.mem e D ∧ ent e d S ∧ (∃ p, M.mem p e ∧ Ω p) ∧
      ∀ i, M.mem i I → ((∃ p, Ω p ∧ ent i p U) ↔ ∃ p, (M.mem p e ∧ Ω p) ∧ ent i p U) := by
  obtain_dep ⟨e,he,ed,meet,cap⟩ := generic_capture Z prep.sys gen prep.omega prep.inf prep.unc
    prep.ccc prep.play hd hit small U
  exact ⟨e,he,ed,meet,fun i hi => read_row Z prep.sys gen he meet cap hi (down i hi)⟩

include prep gen gb chk in
theoremₛ read_bits (hd : M.mem d D) (hit : ∃ p, M.mem p d ∧ Ω p)
    (small : card I a) (Y : (target).Domain) :
    ∃ e H, M.mem e D ∧ ent e d S ∧ (∃ p, M.mem p e ∧ Ω p) ∧
      ∀ i, M.mem i I → ((target).mem (ι i) Y ↔ ∃ p, (M.mem p e ∧ Ω p) ∧ ent i p H) := by
  obtain_dep ⟨t,_,val⟩ := value_name_l (M := M) (B := B) (R := R) (z := B) (U := Ω) Y
  obtain_dep ⟨H,K,bits,meaning⟩ := RowQuotient.name_bits Z prep.sys.order I b t
  obtain_dep ⟨e,he,ed,meet,read⟩ := read_small Z prep gen hd hit small H
    (fun i _ p q hp hq => (bits.down p q hp hq.1 hq.2.2 i).1)
  exact ⟨e,H,he,ed,meet,fun i hi => (meaning Ω gen gb ι chk Y val i hi).1.trans (read i hi)⟩

/-- A row set from any ground table, evaluated in an actual generic
extension. No bound on the number of bits is needed in this direction. -/
theoremₛ evaluate_rows {Γ : M.Domain → Prop} (ord : Cond_order_d M e V e)
    (generic : Generic_d M e V e Γ) (hp : Γ p)
    (j : M.Domain → (extension_l M zf e V e Γ).Domain)
    (checks : ∀ x t, Check_d M p x t → Qval_d M e V e Γ t (j x))
    (all : ∀ x y, y ∈ j x ↔ ∃ i, M.mem i x ∧ j i = y)
    (one : Function.Injective j) (I H : M.Domain) :
    ∃ Y, (extension_l M zf e V e Γ).MemberSubset Y (j I) ∧
      ∀ i, M.mem i I → (j i ∈ Y ↔ ∃ q, Γ q ∧ ent i q H) := by
  have z' := preserves_zfc_l ord Z generic
  have edge := image_entry_iff_l j one all (KP.exists_pair kp) z'.1
  obtain_dep ⟨G,gs,_⟩ := Generic_d.value_set_l zf ord generic j
    (fun x => (gval_check_map_l ord zf generic hp j checks x (j x)).mpr rfl)
  let W := j I
  let T := j H
  obtainₛ Y,law := ⟪i ∈ W | ∃ q ∈ G, entry_sat_l(i,q,T)⟫
  refine ⟨Y,fun y hy => ((law y).mp hy).1,?_⟩
  intro i hi
  constructor
  · intro hy
    obtain_dep ⟨_,r,gr,ir⟩ := (law (j i)).mp hy
    obtain_dep ⟨q,gq,rfl⟩ := (gs r).mp gr
    exact ⟨q,gq,(edge i q H).mpr ir⟩
  rintro ⟨q,gq,iq⟩
  exact (law (j i)).mpr ⟨(all I _).mpr ⟨i,hi,rfl⟩,j q,(gs _).mpr ⟨q,gq,rfl⟩,(edge i q H).mp iq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
