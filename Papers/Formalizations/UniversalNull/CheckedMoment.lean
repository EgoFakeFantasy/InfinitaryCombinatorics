import Formalizations.UniversalNull.CheckedPayoffTable
import Formalizations.UniversalNull.CheckedMaskLaw
import Formalizations.UniversalNull.SectionRestrict
import Formalizations.UniversalNull.CheckedExpectation
import Formalizations.UniversalNull.MaskedMoment
import Formalizations.UniversalNull.OpenInclusion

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

open Samples.Mesh RandomInput
variable {K' H' J' I' F' G' N' f' s' : N₁.Domain}
    (nat : N₁.IsOmega (ι w))
    (ro : Forest.Regular_d N₁ (ι D) (ι R) K' H' (ι z)) (ba : Cba_d tar K' H' (ι z))
    (pan : Panel_d tar K' H' (ι z) J' F')
    (proj : Panel_d tar (ι B) (ι S) (ι z) J' G')
    (lift : ∀ j, N₁.mem j J' → ∀ Y, N₁.mem Y (ι B) →
      (Samples.Vote_d N₁ G' Y j ↔ Samples.Vote_d N₁ F' Y j))
    (tr : Trials_d tar (ι w) J' I' N') (ultra : FilterZF.Maximal_d (ℳ := N₁) I' N')
    (pr : Probability_d pairs w B S z σ)
    (cost : ∀ x r s, Entry_d N₁ x r (ι σ) → Limit_d tar (ι w) N' G' x s → ValueEq_d N₁ r s)
    (hx : M.mem x A)
    (col : Column_d tar (ι w) J' F' (ι T) (ι x) f')

include Z Z' inj full hw ord hb top reg alg nt truth onto nat ro ba pan proj lift tr ultra pr cost hx col in
theoremₛ checked_moment (wb : M.mem W B)
    (mom : MaskedMoment_d pairs w D R b B S z σ t x W r)
    (cut : CutMean_d tar s' (ι W) f' N' F' J' (ι w))
    (enum : Nat → M.Domain) (surj : Function.Surjective enum) : ValueEq_d N₁ s' (ι r) := by
  obtain_dep ⟨C,L,c,v,U,y,nc,hy,mask,tb,est⟩ := mom
  have nt' := checked_state Z hw Z' ι inj full ord hb top nt seq onto
  have nc' := checked_state Z hw Z' ι inj full ord hb top nc seq onto
  have ta' := checked_truth Z hw Z' ι inj full ord hb top reg nt truth seq onto ro
  have tb' := checked_truth Z hw Z' ι inj full ord hb top reg nc tb seq onto ro
  have mask' := checked_name_mask Z Z' ι inj full ord hb top nt seq onto nc mask
  have real := truth_realizations Z' ordN ro bt high tb' nc'
  obtain_dep ⟨g,row⟩ := column_exists Z' seq onto ordN nat ro ba tb'.1 ((im).mpr hy) real pan
  obtain_dep ⟨a,ma⟩ := mean_exists Z' nat tr row.1
  have ha := mean_real Z' nat tr row.1 ma
  have sa := masked_mean Z' nat ba ((im).mpr hx) ordN ro seq onto bt high nt' nc' ta' tb'
    ((im).mpr hy) mask' (old_member Z Z' ι inj full reg ro wb) pan col row tr ultra cut ma
  have small : ∀ i, N₁.mem i (ι C) → ∀ n, N₁.mem n (ι w) → ∀ k, N₁.mem k (ι w) →
      ∀ Y, Mark_d N₁ (ι U) i n k Y → N₁.mem Y (ι B) := by
    intro i hi n hn k hk Y m
    obtain ⟨i,hi₀,rfl⟩ := (full _ _).mp hi
    obtain ⟨n,hn₀,rfl⟩ := (full _ _).mp hn
    obtain ⟨k,hk₀,rfl⟩ := (full _ _).mp hk
    obtain ⟨Y,my,rfl⟩ := (checked_mark Z Z' ι inj full).mp m
    exact (im).mpr (mark_mem tb.1 hi₀ hn₀ hk₀ my)
  have own : Expected_d tar (ι w) (ι B) (ι S) (ι z) (ι σ) (ι U) (ι y) a := by
    refine ⟨ha,J',I',N',G',g,a,proj,tr,ultra,?_,
      restrict_column Z' small pan proj lift ((im).mpr hy) row,ma,same_digit_value Z' ha⟩
    obtain_dep ⟨_,_,_,ff,lim⟩ := limits_exist Z' nat ultra (ι B) G'
    intro d hd u du
    obtain_dep ⟨v,_,dv⟩ := ff.2.2 _ hd
    exact ⟨v,lim _ _ dv,cost _ _ _ du (lim _ _ dv)⟩
  have apart := separate_charge Z hy ord reg enum surj hb top nc tb
  have price := charge_of_price Z pr
  have price' := transfer_charge Z Z' ι inj full hw price
  have ar := checked_expectation Z hw Z' ι inj full nat price est
    (fun n hn => digit_cuts Z hw alg ⟨n,hn⟩ apart) price'
    (fun _ _ _ xr xs => by
      obtain rfl := price'.1.choose_spec.2.1.2 _ _ _ xr xs
      exact same_digit_value Z' (price'.2.1 _ _ xr).1) own
  obtain_dep ⟨h,ph,ms⟩ := cut
  exact eq_chain Z' nat (mean_real Z' nat tr ph.1 ms) ha (transfer_real Z Z' ι inj full hw nat est.1)
    sa ⟨ar.2,ar.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
