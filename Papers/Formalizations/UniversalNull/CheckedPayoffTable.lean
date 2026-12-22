import Formalizations.UniversalNull.CheckedRating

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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
open Samples Samples.Pricing Samples.Average Samples.Disintegration Birth BooleanZF
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
variable (ord : Cond_order_d M D R D)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (reg : Forest.Regular_d M D R B S z) (alg : Cba_d pairs B S z)
    (nt : NamedCharge_d M w D R b A E o t)
    (truth : TruthDigits_d M w D R b t A B T)
    (seq : Nat → N₁.Domain) (onto : Function.Surjective seq)
local_alias "ordN" => image_cond_order_l kp Z'.1 ι inj full ord
local_alias "bt" => (im).mpr hb
local_alias "high" => checked_roof Z Z' ι inj full top
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
variable {Ξ : N₁.Domain → Prop} (gg : Generic_d N₁ (ι D) (ι R) (ι D) Ξ)
local_alias "Old" => extension_l M zf D R D (fun p => Ξ (ι p))
local_alias "New" => extension_l N₁ (ZFC.models_zf_l Z') (ι D) (ι R) (ι D) Ξ
local_alias "qv" => Qval_d M D R D (fun p => Ξ (ι p))
local_alias "qv'" => Qval_d N₁ (ι D) (ι R) (ι D) Ξ
local_alias "gs" => old_generic Z Z' ι inj full gg
local_alias "oz" => preserves_zfc_l ord Z gs
local_alias "nz" => preserves_zfc_l ordN Z' gg

include Z Z' inj full ord hb top nt truth hw onto

theoremₛ checked_state_digits : StateDigits Z' ordN (ι b) (ι t) (ι w) (ι A) (ι T) := by
  intro Γ g
  obtain_dep ⟨p,gp⟩ := g.inhabited
  obtain_dep ⟨e',ce',ef',ei'⟩ := check_map_l ordN (ZFC.models_zf_l Z') g
    (g.upward _ _ gp bt (high _ (g.proper _ gp).1))
  obtain_dep ⟨e,ce,ei,ef,j,ji,jf,jv,comm⟩ := checked_square Z Z' ι inj full ord hb top g e' ce'
  obtain_dep ⟨u,vu⟩ := name_value_l (R := R) (z := D) (U := fun p => Γ (ι p)) nt.1
  have vs := jv _ _ vu
  have ns := checked_state Z hw Z' ι inj full ord hb top nt seq onto
  have price := read_charge Z' ordN g bt high e' ce' ns vs
  have big := preserves_zfc_l ordN Z' g
  have small := old_generic Z Z' ι inj full g
  have prev := preserves_zfc_l ord Z small
  obtain_dep ⟨K,code⟩ := code_charge big price
  refine ⟨e',j u,K,ce',ei',ef',vs,code,?_⟩
  intro a ha r pay n hn k hk Y mark
  have ar := (code _ ((image_member_l e' ei' ef').mpr ha) _).mp pay
  obtain_dep ⟨x,hx,rfl⟩ := (full _ _).mp ha
  obtain_dep ⟨n,hn₀,rfl⟩ := (full _ _).mp hn
  obtain_dep ⟨k,hk₀,rfl⟩ := (full _ _).mp hk
  obtain_dep ⟨Y,my,rfl⟩ := (checked_mark Z Z' ι inj full).mp mark
  have read := read_true_digit Z ord small hb top truth e ce ei ef vu hx hn₀ hk₀ my
  have ed := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l prev))) big.1
  constructor
  · rintro ⟨p,gp,py⟩
    obtain ⟨d,dy,rfl⟩ := (full _ _).mp py
    obtain_dep ⟨v,xv,nk⟩ := read.mpr ⟨d,gp,dy⟩
    have h := (ed _ _ _).mp xv
    rw [comm] at h
    have eq := price.1.choose_spec.2.1.2 _ _ _ ar h
    rw [eq,← comm,← comm]
    exact (ed _ _ _).mp nk
  intro nk
  obtain_dep ⟨v,_,xv⟩ := (read_charge Z ord small hb top e ce nt vu).1.choose_spec.2.2.2 _
    ((image_member_l e ei ef).mpr hx)
  have h := (ed _ _ _).mp xv
  rw [comm] at h
  rw [price.1.choose_spec.2.1.2 _ _ _ ar h,← comm,← comm] at nk
  obtain ⟨d,gd,dy⟩ := read.mp ⟨v,xv,(ed _ _ _).mpr nk⟩
  exact ⟨ι d,gd,(im).mpr dy⟩

include reg in
theoremₛ checked_truth {B' S' z' : N₁.Domain}
    (ro : Forest.Regular_d N₁ (ι D) (ι R) B' S' z') :
    TruthDigits_d N₁ (ι w) (ι D) (ι R) (ι b) (ι t) (ι A) B' (ι T) := by
  exact force_digits Z' ordN bt high seq onto (checked_table Z Z' ι inj full reg ro truth.1)
    (checked_state_digits Z hw Z' ι inj full ord hb top nt truth seq onto)
    (checked_state Z hw Z' ι inj full ord hb top nt seq onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
