import Formalizations.UniversalNull.PreparationSubset
import Formalizations.UniversalNull.PreparationEscape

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

variable (M : Structure.{u}) in
set_predicate ReadsAt_d / readsAt_m (d Y I G U) bound in M :=
  ⟪(∃ p ∈ d, p ∈ G) ∧ ∃ T ∈ U,
    ∀ i ∈ I, i ∈ Y ↔ ∃ q ∈ d, q ∈ G ∧ entry_sat_l(i,q,T)⟫

theoremₛ reading_stages (small : card F k)
    (reads : ∀ Y, M.mem Y F → ∃ d, M.mem d D ∧ ReadsAt_d M d Y I G U) :
    ∃ E, M.MemberSubset E D ∧ card E k ∧
      ∀ Y, M.mem Y F → ∃ d, M.mem d E ∧ ReadsAt_d M d Y I G U := by
  let ρ := (((Definable.nilEnv U).push U).push G).push I
  let φ : BinarySchema 3 := {code := closedₛ[readsAt_m_freeClosed] readsAt_m}
  have law Y d : φ.denote ρ Y d ↔ ReadsAt_d M d Y I G U :=
    readₛ readsAt_sat_l M Z.1 ((ρ.push Y).push d)
  obtain_dep ⟨f,ff,ok⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := F) (Y := D) (by
    intro Y hy
    obtain_dep ⟨d,hd,r⟩ := reads Y hy
    exact ⟨d,hd,(law Y d).mpr r⟩)
  obtainₛ E,ran := ⟪ranₛ(f)⟫
  refine ⟨E,?_,CantorMass.trans Z (family_size Z ff ran) small,?_⟩
  · intro d hd
    obtain_dep ⟨Y,yd⟩ := (ran d).mp hd
    exact ff.output_mem_of_pairMember yd
  intro Y hy
  obtain_dep ⟨d,_,yd⟩ := ff.2.2 Y hy
  exact ⟨d,(ran d).mpr ⟨Y,yd⟩,(law Y d).mp (ok Y d yd)⟩

include prep gen full inj in
theoremₛ reads_at_iff {G Y : (target).Domain}
    (gs : ∀ x, (target).mem x G ↔ ∃ p, Ω p ∧ ι p = x)
    (pu : pow U W) (pr : prod W I B) (hd : M.mem d D) :
    ReadsAt_d (target) (ι d) Y (ι I) G (ι U) ↔
      (∃ p, M.mem p d ∧ Ω p) ∧ ∃ H, ∀ i, M.mem i I →
        ((target).mem (ι i) Y ↔ ∃ p, (M.mem p d ∧ Ω p) ∧ ent i p H) := by
  have edge := image_entry_iff_l ι inj full (KP.exists_pair kp) (ez).1
  have gm p : (target).mem (ι p) G ↔ Ω p := by
    rw [gs]
    exact ⟨fun ⟨q,hq,eq⟩ => inj eq ▸ hq,fun h => ⟨p,h,rfl⟩⟩
  constructor
  · rintro ⟨⟨q,hq,gq⟩,t,ht,spec⟩
    obtain_dep ⟨p,hp,rfl⟩ := (full d q).mp hq
    obtain_dep ⟨H,_,rfl⟩ := (full U t).mp ht
    refine ⟨⟨p,hp,(gm p).mp gq⟩,H,?_⟩
    intro i hi
    rw [spec (ι i) ((image_member_l ι inj full).mpr hi)]
    constructor
    · rintro ⟨v,hv,gv,iv⟩
      obtain_dep ⟨r,hr,rfl⟩ := (full d v).mp hv
      exact ⟨r,⟨hr,(gm r).mp gv⟩,(edge i r H).mpr iv⟩
    rintro ⟨r,⟨hr,gr⟩,ir⟩
    exact ⟨ι r,(image_member_l ι inj full).mpr hr,(gm r).mpr gr,(edge i r H).mp ir⟩
  rintro ⟨⟨p,hp,gp⟩,H,law⟩
  obtain_dep ⟨T,tw,spec⟩ := trim_graph Z pr H
  refine ⟨⟨ι p,(image_member_l ι inj full).mpr hp,(gm p).mpr gp⟩,ι T,(image_member_l ι inj full).mpr ((pu T).mpr tw),?_⟩
  intro v hv
  obtain_dep ⟨i,hi,rfl⟩ := (full I v).mp hv
  rw [law i hi]
  constructor
  · rintro ⟨r,⟨hr,gr⟩,ir⟩
    exact ⟨ι r,(image_member_l ι inj full).mpr hr,(gm r).mpr gr,
      (edge i r T).mp ((spec i hi r (prep.sys.inside d hd r hr).1).mp ir)⟩
  rintro ⟨u,hu,gu,iu⟩
  obtain_dep ⟨r,hr,rfl⟩ := (full d u).mp hu
  exact ⟨r,⟨hr,(gm r).mp gu⟩,(spec i hi r (prep.sys.inside d hd r hr).1).mpr
    ((edge i r T).mpr iu)⟩

include prep gen gb chk full inj in
/-- A new family of at most k subsets of I needs only a ground set of
at most k stages. The stages need not themselves be compatible. -/
theoremₛ cover_family (inf : M.IsInfiniteCardinal pairs w k) (cc : Ccc_d M pairs k B R B)
    (small : card I a) {F : (target).Domain}
    (size : (target).CardinalLessOrEqual (pairing ez) F (ι k)) :
    ∃ K, M.MemberSubset K D ∧ card K k ∧
      ∀ Y, (target).mem Y F → ∃ d, M.mem d K ∧ (∃ p, M.mem p d ∧ Ω p) ∧
        ∃ H, ∀ i, M.mem i I →
          ((target).mem (ι i) Y ↔ ∃ p, (M.mem p d ∧ Ω p) ∧ ent i p H) := by
  obtainₛ W,pr := ⟪I × B⟫ using pairs
  obtainₛ U,pu := ⟪𝒫(W)⟫
  obtain_dep ⟨G,gs,_⟩ := Generic_d.value_set_l zf prep.sys.order gen ι
    (fun x => (gval_check_map_l prep.sys.order zf gen gb ι chk x (ι x)).mpr rfl)
  obtain_dep ⟨d,hd,bd⟩ := prep.sys.located b (gen.proper b gb).1 (gen.proper b gb).2
  obtain_dep ⟨E,ed,le,get⟩ := reading_stages ez (D := ι D) (I := ι I) (U := ι U) (G := G) size (by
    intro Y _
    obtain_dep ⟨e,H,he,_,hit,law⟩ := read_bits Z prep gen gb ι chk hd ⟨b,bd,gb⟩ small Y
    exact ⟨ι e,(full D _).mpr ⟨e,he,rfl⟩,
      (reads_at_iff Z prep gen ι full inj gs pu pr he).mpr ⟨hit,H,law⟩⟩)
  obtainₛ C,prod' := ⟪k × k⟫ using pairs
  have id := CantorMass.refl Z k
  obtain_dep ⟨K,kd,kc,ek⟩ := ccc_set_cover_l prep.sys.order Z gen cc gb id id prod'
    ι inj full chk ed le
  refine ⟨K,kd,CantorMass.trans Z kc (ZF.infinite_product_l pairs zf prep.omega inf id id prod'),?_⟩
  intro Y hy
  obtain_dep ⟨v,hv,law⟩ := get Y hy
  obtain_dep ⟨e,he,rfl⟩ := (full K v).mp (ek v hv)
  exact ⟨e,he,(reads_at_iff Z prep gen ι full inj gs pu pr (kd e he)).mp law⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
