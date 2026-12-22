import Formalizations.UniversalNull.LocalMarks

/-! Translate the local mark bound into a forcing assertion on two genuinely evaluated names. The smaller generic is obtained by the actual projection. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput Compression
variable (alg : Cba_d pairs B S z) (ord : Cond_order_d M D R D)
variable {W₂ α₀ β₀ γ₀ α₁ β₁ γ₁ τ₀ τ₁ χ φ Ω : M.Domain}
open Prefix
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (part : PositivePart_d M B S z N O) (big : Cond_order_d M N O N)
    (hi : M.mem b₀ N) (roof : ∀ a, M.mem a N → ent a b₀ O)
    (nt : NamedCharge_d M w N O b₀ A E o t) (nu : NamedCharge_d M w N O b₀ C L c u)
    (tx : PartRead Z w N O b₀ t A B T₀) (ty : PartRead Z w N O b₀ u C B T₁)
    (hx : M.mem x A) (hy : M.mem y C) (sw : Cbh_d pairs B S z B S z χ)
    (tests : HasComparisons_d pairs w B S z T Q D χ A T₀ x C T₁ y)
variable (reg : Forest.Regular_d M D R K H a₀)
    (hb : M.mem b D) (top₀ : ∀ p, M.mem p D → ent p b R)
    (joint : NamedCharge_d M w D R b B S z v)
    (truth : TruthDigits_d M w D R b v B K T) (ct : ContinuousName Z ord w b B S v)
    (live : ∀ d, M.mem d B → d ≠ z → ∃ p, M.mem p D ∧ ChargeAt_d M D R b v d p)
    (sub : M.MemberSubset Q B) (closed : StableMeets_d pairs B S Q)
    (gen : ∀ H, Old_d pairs B S z H → M.MemberSubset Q H → M.MemberSubset B H)
    (top : ∀ x, Bsup_d pairs B S B x → M.mem x Q)
variable (proj : Projection_d pairs N O N O f)
    (sec : Section_d pairs N O N O f l)
    (onpos : ∀ Y W, M.mem Y N → ent Y W χ → ent Y W l)
    (mvd : Nmap_d M l u u₁)

include hw alg onto part big hi roof nt nu tx ty hx hy sw tests ord reg hb top₀ joint truth ct live sub closed gen top proj sec onpos mvd in
theoremₛ comparison_cross : CrossPrice_d M N O b₀ u₁ t y x := by
  have nv := mapped_state Z hw big big proj hi roof sec hi roof nu mvd enum onto
  apply (cross_price Z big enum onto hi roof nv.1 nt.1).mpr
  intro Γ gs e chk inj full K' H' vk vh s' r' ys xr
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  have gb := gs.upward _ _ gp hi (roof _ (gs.proper _ gp).1)
  let Ω := projected M N O f Γ
  have go := project_generic Z big proj gs
  obtain_dep ⟨ι,ci,ii,ifull,m,mi,mf,same,vals⟩ := section_extension Z big big proj hi roof gs sec gb e chk
  obtain_dep ⟨h,uh⟩ := name_value_l (R := O) (z := N) (U := Ω) nu.1
  have eq := qval_unique_l vk (vals _ _ _ uh mvd)
  have zz := preserves_zfc_l big Z gs
  have right := read_charge Z big gs hi roof e chk nt vh
  have left := read_charge Z big gs hi roof e chk nv vk
  apply cost_digit_agreement zz e inj full (left.2.1 _ _ ys).1 (right.2.1 _ _ xr).1 ys xr
  intro n hn j hj i hi' dy dx
  obtain_dep ⟨X,xb,mx,_⟩ := tx.1 x hx _ hn _ hi'
  obtain_dep ⟨Y,yb,my,_⟩ := ty.1 y hy _ hn _ hj
  have gx := (tx.2 Γ gs e chk inj full _ vh _ hx _ hn _ hi' _ mx).mp dx
  rw [eq,← same y,← same n,← same j] at dy
  have dg := (cost_digit_image (preserves_zfc_l big Z go) zz m mi mf).mp dy
  have oy : Ω Y := (ty.2 Ω go ι ci ii ifull _ uh _ hy _ hn _ hj _ my).mp dg
  obtain_dep ⟨W,wb,yw⟩ := sw.function.2.2 _ yb
  have gw : Γ W := by
    have yl := onpos _ _ (go.proper _ oy).1 yw
    change projected M N O f Γ Y at oy
    rw [← section_pull Z big sec gs] at oy
    obtain_dep ⟨U,yu,gu⟩ := oy
    exact sec.1.1.2 _ _ _ yu yl ▸ gu
  obtain_dep ⟨r,gr,rx,rw⟩ := gs.directed X W gx gw
  obtain ⟨rb,live'⟩ := (part.1 _).mp (gs.proper _ gr).1
  obtain_dep ⟨d,meet⟩ := alg.meet _ _ xb wb
  have rd := (meet.2 _ rb).mpr ⟨((part.2 _ _).mp rx).2.2,((part.2 _ _).mp rw).2.2⟩
  have ne : d ≠ z := fun dz => live' (alg.order.antisymm _ _ rb alg.bot_mem (dz ▸ rd) (alg.bot_le _ rb))
  have near := local_marks Z hw alg ord enum onto part big hi roof nt nu tx ty hx hy sw tests reg hb top₀
    joint truth ct live sub closed gen top ⟨n,hn⟩ ⟨i,hi'⟩ ⟨j,hj⟩ mx my yw meet ne
  exact ⟨(digit_gap_iff Z hw ⟨j,hj⟩ ⟨i,hi'⟩).mpr near.2,(digit_gap_iff Z hw ⟨i,hi'⟩ ⟨j,hj⟩).mpr near.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
