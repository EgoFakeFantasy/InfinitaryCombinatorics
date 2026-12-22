import Formalizations.UniversalNull.CheckedRating
import Formalizations.UniversalNull.CrossMarks
import Formalizations.UniversalNull.LargerRates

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

variable (nc : NamedCharge_d M w D R b C L c v) (mask : NameMask_d M D R b t v W x y)
include Z Z' inj full ord hb top nt nc mask

include gg in
theoremₛ checked_mask_read (e' : N₁.Domain → (New).Domain)
    (ce' : ∀ x t, Check_d N₁ (ι b) x t → qv' t (e' x))
    {a d r s : (New).Domain} (va : qv' (ι t) a) (vd : qv' (ι v) d)
    (xr : Entry_d (New) (e' (ι x)) r a) (ys : Entry_d (New) (e' (ι y)) s d) :
    ((∃ p, Ξ p ∧ N₁.mem p (ι W)) → ValueEq_d (New) r s) ∧
    (¬ (∃ p, Ξ p ∧ N₁.mem p (ι W)) → ¬ NonzeroValue_d (New) s) := by
  obtain_dep ⟨e,ce,ei,ef,j,ji,jf,jv,comm⟩ := checked_square Z Z' ι inj full ord hb top gg e' ce'
  obtain_dep ⟨u,vu⟩ := name_value_l (R := R) (z := D) (U := fun p => Ξ (ι p)) nt.1
  obtain_dep ⟨l,vl⟩ := name_value_l (R := R) (z := D) (U := fun p => Ξ (ι p)) nc.1
  rw [← qval_unique_l (jv _ _ vu) va,← comm] at xr
  rw [← qval_unique_l (jv _ _ vl) vd,← comm] at ys
  have pull := fun {x y t} (xy : Entry_d (New) x y (j t)) =>
    image_entry_pull_l (ZF.modelsKP (ZFC.models_zf_l oz)) (nz).1 j ji jf xy
  obtain_dep ⟨x',r',xr',xx,rfl⟩ := pull xr
  obtain_dep ⟨y',s',ys',yy,rfl⟩ := pull ys
  obtain rfl := ji xx
  obtain rfl := ji yy
  have read := name_mask_read Z ord hb top mask gs e ce ei ef vu vl xr' ys'
  constructor
  · rintro ⟨q,gq,qw⟩
    obtain ⟨p,pw,rfl⟩ := (full _ _).mp qw
    exact transfer_value_eq oz nz j ji jf (read.1 ⟨p,gq,pw⟩)
  rintro no ⟨n,k,nk,i,hi⟩
  obtain_dep ⟨a,h,ah,_,rfl⟩ := pull nk
  obtain_dep ⟨i,ih,_⟩ := (jf _ _).mp hi
  exact read.2 (fun ⟨p,gp,pw⟩ => no ⟨ι p,gp,(im).mpr pw⟩) ⟨a,h,ah,i,ih⟩

include onto in
theoremₛ checked_name_mask :
    NameMask_d N₁ (ι D) (ι R) (ι b) (ι t) (ι v) (ι W) (ι x) (ι y) := by
  have az := ZFC.models_zf_l Z'
  obtain_dep ⟨G,ng⟩ := gname_exists_l az bt
  obtain_dep ⟨i,ci,ni,_⟩ := zf_check_l N₁ az bt (ι W)
  obtain_dep ⟨j,cj,nj,_⟩ := zf_check_l N₁ az bt (ι x)
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l N₁ az bt (ι y)
  refine ⟨G,i,j,k,ng,ci,cj,ck,?_⟩
  let ξ : Env N₁ 6 := ⟨Surface.sp_cons (ι v) (Surface.sp_cons (ι t) (Surface.sp_cons G
    (Surface.sp_cons i (Surface.sp_cons j (Surface.sp_cons k (Fin.elim0)))))),fun _ => ι D⟩
  have names : ∀ i, Name_d N₁ (ι D) (ξ.bound i) :=
    Fin.cases (checked_name Z Z' ι inj full nc.1) (Fin.cases (checked_name Z Z' ι inj full nt.1)
      (Fin.cases ng.1 (Fin.cases ni (Fin.cases nj (Fin.cases nk (fun i => i.elim0))))))
  intro p hp ne
  apply forces_countable_l ordN az seq onto crossMaskLaw_m crossMaskLaw_m_freeClosed ξ names hp ne
  intro Γ g gp η val
  obtain_dep ⟨e,chk,ef,ei⟩ := check_map_l ordN az g (g.upward _ _ gp bt (high _ hp))
  have trace := gname_value_l az ordN g ng (val 2) e chk
  let N := extension_l N₁ az (ι D) (ι R) (ι D) Γ
  apply (crossMaskLaw_sat_l N (preserves_zfc_l ordN Z' g).1 η).mpr
  change CrossMaskLaw_d N (η.bound 0) (η.bound 1) (η.bound 2) (η.bound 3) (η.bound 4) (η.bound 5)
  have eW : η.bound 3 = e (ι W) := qval_unique_l (val 3) (chk _ _ ci)
  have ex : η.bound 4 = e (ι x) := qval_unique_l (val 4) (chk _ _ cj)
  have ey : η.bound 5 = e (ι y) := qval_unique_l (val 5) (chk _ _ ck)
  rw [eW,ex,ey]
  intro r s xr ys
  have h := checked_mask_read Z Z' ι inj full ord hb top nt g nc mask e chk (val 1) (val 0) xr ys
  have hits := trace_hit e trace ei ef (ι W)
  exact ⟨fun h' => h.1 (hits.mp h'),fun h' => h.2 (mt hits.mpr h')⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
