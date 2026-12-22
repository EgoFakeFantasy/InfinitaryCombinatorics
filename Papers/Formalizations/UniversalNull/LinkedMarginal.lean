import Formalizations.UniversalNull.SectionExtension
import Formalizations.UniversalNull.RateAgreement
import Formalizations.UniversalNull.ForceCharge
import Formalizations.UniversalNull.MixedPrice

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    {Ξ : M.Domain → Prop} (gg : Generic_d M C S C Ξ)
local_alias "atD" => extension_l M zf D V D
local_alias "atC" => extension_l M zf C S C
variable (sec : Section_d pairs C S D V f L)
local_alias "Ω₀" => projected M D V f Ξ
local_alias "smallExt" => atD (projected M D V f Ξ)
local_alias "largeExt" => atC Ξ


open RandomInput Samples Samples.Pricing Samples.Disintegration Birth
local_alias "early" => atD Ω
variable (pass : ∀ p x, ent p x L → (Ξ x ↔ Ω p))
    (gc : Ξ c) (e₀' : M.Domain → (early).Domain)
    (ce₀ : ∀ x t, Check_d M b x t → Qval_d M D V D Ω t (e₀' x))
    (ι : M.Domain → (largeExt).Domain)
    (ce : ∀ x t, Check_d M c x t → Qval_d M C S C Ξ t (ι x))

include od gen gg sec pass in
theoremₛ linked_filters : projected M D V f Ξ = Ω := by
  rw [← section_pull Z od sec gg]
  funext p
  apply propext
  constructor
  · rintro ⟨x,px,gx⟩
    exact (pass _ _ px).mp gx
  intro gp
  obtain_dep ⟨x,_,px⟩ := sec.1.2.2 _ (gen.proper _ gp).1
  exact ⟨x,px,(pass _ _ px).mpr gp⟩

include od oc pr gen hb top gg sec pass gc ce₀ ce

theoremₛ linked_sections :
    ∃ m : (early).Domain → (largeExt).Domain, Function.Injective m ∧
      (∀ x u, (largeExt).mem u (m x) ↔ ∃ a, (early).mem a x ∧ m a = u) ∧
      (∀ x, m (e₀' x) = ι x) ∧
      ∀ a s t, Qval_d M D V D Ω s a → Nmap_d M L s t → Qval_d M C S C Ξ t (m a) := by
  have ext := section_extension Z od oc pr hb top gg sec gc ι ce
  rw [linked_filters Z od gen gg sec pass] at ext
  obtain_dep ⟨j,cj,_,_,m,mi,mf,comm,val⟩ := ext
  refine ⟨m,mi,mf,?_,val⟩
  intro x
  obtain_dep ⟨r,cr,_⟩ := zf_check_l M zf hb x
  rw [qval_unique_l (ce₀ _ _ cr) (cj _ _ cr)]
  exact comm _

theoremₛ linked_marginal (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (inj : Function.Injective ι)
    (full : ∀ x u, (largeExt).mem u (ι x) ↔ ∃ y, M.mem y x ∧ ι y = u)
    (nt : NamedCharge_d M w C S c A R o t)
    (map : Nmap_d M L s v) (ag : NamedAgreement_d M C S c v h t)
    {a : (early).Domain} {d : (largeExt).Domain}
    (sa : Qval_d M D V D Ω s a) (td : Qval_d M C S C Ξ t d) :
    ∃ m : (early).Domain → (largeExt).Domain, Function.Injective m ∧
      (∀ x u, (largeExt).mem u (m x) ↔ ∃ a, (early).mem a x ∧ m a = u) ∧
      (∀ x, m (e₀' x) = ι x) ∧ Marginal_d largeExt (ι h) (m a) d := by
  obtain_dep ⟨m,mi,mf,comm,val⟩ :=
    linked_sections Z od oc pr gen hb top gg sec pass gc e₀' ce₀ ι ce
  have law := read_agreement Z oc hc high ag _ gg ι ce inj full _ _ (val _ _ _ sa map) td
  have cost := read_charge Z oc gg hc high ι ce nt td
  refine ⟨m,mi,mf,comm,?_⟩
  intro x y r s xy xr ys
  obtain ⟨u,yu,eq⟩ := law _ _ _ xy xr
  exact cost.1.choose_spec.2.1.2 _ _ _ yu ys ▸ eq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
