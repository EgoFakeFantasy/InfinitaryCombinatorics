import Formalizations.UniversalNull.PriceOver
import Formalizations.UniversalNull.MaskedRead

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
local_alias "atD" => extension_l M zf D V D
variable (e : M.Domain → (atD Ω).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M D V D Ω t (e x))
    (inj : Function.Injective e)
    (full : ∀ q v, (atD Ω).mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' S' : (atD Ω).Domain}
    (src : ∀ y, (atD Ω).mem y P' ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y)
    (op : ∀ p q, (atD Ω).mem (e p) P' → (atD Ω).mem (e q) P' →
        (Entry_d (atD Ω) (e p) (e q) S' ↔ ent p q S))
    (small : Cond_order_d (atD Ω) P' S' P')

variable (ou : Cond_order_d M U R U) (pg : Projection_d pairs U R C S g)
    (comp : Composite_d M g f h)
    (hc : M.mem c C) (high : ∀ p, M.mem p C → ent p c S)
    {Q' R' : (atD Ω).Domain}
    (dst : ∀ y, (atD Ω).mem y Q' ↔ ∃ p, M.mem p U ∧ Accepted M h Ω p ∧ e p = y)
    (oq : ∀ p q, (atD Ω).mem (e p) Q' → (atD Ω).mem (e q) Q' →
        (Entry_d (atD Ω) (e p) (e q) R' ↔ ent p q R))
    (large : Cond_order_d (atD Ω) Q' R' Q')
local_alias "ez" => preserves_zfc_l od Z gen
local_alias "tar" => kpair_interpretation_l (atD Ω) (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))

include pr gen src op hc high in
theoremₛ quotient_top : (atD Ω).mem (e c) P' ∧
    ∀ y, (atD Ω).mem y P' → Entry_d (atD Ω) y (e c) S' := by
  obtain_dep ⟨i,gi⟩ := gen.inhabited
  obtain_dep ⟨q,hq,qi⟩ := pr.2.1 _ (gen.proper _ gi).1
  obtain_dep ⟨j,hj,cj⟩ := pr.1.2.2 _ hc
  have gj := gen.upward _ _ gi hj (pr.2.2.1 _ _ _ _ qi cj (high _ hq))
  have he := (src _).mpr ⟨c,hc,⟨j,cj,gj⟩,rfl⟩
  refine ⟨he,?_⟩
  intro y hy
  obtain_dep ⟨x,hx,_,rfl⟩ := (src _).mp hy
  exact (op _ _ hy he).mpr (high _ hx)

include inj full src op pg comp dst oq in
theoremₛ quotient_projection :
    (∀ y, (atD Ω).mem y Q' → ∃ p, M.mem p U ∧ e p = y) ∧
    (∀ p x, ent p x g → ((atD Ω).mem (e p) Q' ↔ (atD Ω).mem (e x) P')) ∧
    ∃ H', Projection_d tar Q' R' P' S' H' ∧
      ∀ y x, Entry_d (atD Ω) y x H' ↔ (atD Ω).mem y Q' ∧ Entry_d (atD Ω) y x (e g) := by
  have keep p x (px : ent p x g) : (atD Ω).mem (e p) Q' ↔ (atD Ω).mem (e x) P' := by
    constructor
    · intro hp
      obtain_dep ⟨q,_,⟨i,qi,gi⟩,eq⟩ := (dst _).mp hp
      obtain rfl := inj eq
      obtain_dep ⟨z,qz,zi⟩ := (comp _ _).mp qi
      obtain rfl := pg.1.1.2 _ _ _ px qz
      exact (src _).mpr ⟨_,pg.1.output_mem_of_pairMember px,⟨i,zi,gi⟩,rfl⟩
    intro hx
    obtain_dep ⟨y,_,⟨i,yi,gi⟩,eq⟩ := (src _).mp hx
    obtain rfl := inj eq
    exact (dst _).mpr ⟨_,pg.1.input_mem_of_pairMember px,
      ⟨i,(comp _ _).mpr ⟨_,px,yi⟩,gi⟩,rfl⟩
  have cover y (hy : (atD Ω).mem y Q') : ∃ p, M.mem p U ∧ e p = y := by
    obtain_dep ⟨p,hp,_,eq⟩ := (dst _).mp hy
    exact ⟨p,hp,eq⟩
  have first y (hy : (atD Ω).mem y P') : ∃ p, M.mem p C ∧ e p = y := by
    obtain_dep ⟨p,hp,_,eq⟩ := (src _).mp hy
    exact ⟨p,hp,eq⟩
  obtain_dep ⟨F,pf,rule⟩ := restrict_projection Z ez e inj full pg cover first oq op keep
  exact ⟨cover,keep,F,pf,rule⟩

include oc pr hb top chk inj full src op small ou pg comp hc high dst oq large in
theoremₛ price_inside (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (fa : Fa_d pairs w C S c U R g) :
    ∃ H', Projection_d tar Q' R' P' S' H' ∧ Fa_d tar (e w) P' S' (e c) Q' R' H' ∧
      ∀ y x, Entry_d (atD Ω) y x H' ↔ (atD Ω).mem y Q' ∧ Entry_d (atD Ω) y x (e g) := by
  obtain_dep ⟨cover,keep,F,pf,rule⟩ := quotient_projection Z od gen e inj full src op pg comp dst oq
  obtain_dep ⟨lst,all⟩ := extension_countable_l zf (B := D) (R := V) (z := D) (G := Ω) enum onto
  obtain ⟨hc',high'⟩ := quotient_top Z pr gen e src op hc high
  refine ⟨F,pf,force_paid ez small large pf hc' high' lst all ?_,rule⟩
  intro Ξ gg j cj ji _ _ _
  obtain ⟨gc,m,rel,mi,mo,over⟩ := fibre_extension Z od oc pr gen hb top e chk inj full
    src op small gg enum onto
  let G := fun p => Ξ (e p)
  have targetZ := preserves_zfc_l small ez gg
  let N₂ := extension_l (atD Ω) (ZFC.models_zf_l ez) P' S' P' Ξ
  have iso : Miso_over_d (extension_l M zf C S C G) N₂ (Gval_d M C S C G)
      (fun x y => j (e x) = y) := by
    obtain_dep ⟨t,gt⟩ := gg.inhabited
    have ge := gg.upward _ _ gt hc' (high' _ (gg.proper _ gt).1)
    exact ⟨m,rel,mi,mo,fun x a => (over x a).trans
      (gval_check_map_l small (ZFC.models_zf_l ez) gg ge j cj _ _)⟩
  obtain_dep ⟨L',T',read,ord,co,price⟩ := price_over Z oc ou pg gc hc high targetZ
    (fun x => j (e x)) iso fa
  obtain ⟨rd,ord'⟩ := masked_read Z ez e inj full pg cover oq keep rule gg j ji read ord
  exact ⟨L',T',rd,ord',co,price⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
