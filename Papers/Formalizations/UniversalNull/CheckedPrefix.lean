import Formalizations.UniversalNull.UnarySection
import Formalizations.UniversalNull.DiagonalChecked

/-! Transport finite prefix concatenation along a full membership embedding.
Induction takes place over the receiving model's naturals. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open RandomInput Guardrail.Prediction

include Z in
theoremₛ addition_graph (hw : M.IsOmega w) (n : M.Domain) (ff : fn f w w)
    (rec : ∀ i, M.mem i w → ∀ j, ent i j f → ∀ a,
      M.mem a j ↔ M.mem a n ∨ ∃ l, M.mem l i ∧ ent l a f)
    (hi : M.mem i w) (ij : ent i j f) : plus j n i := by
  obtainₛ D,cut := ⟪i ∈ w | ∃ j, entry_sat_l(i,j,f) ∧
    ¬ Formula.satisfies_isOrdinalAddition_iff(j,n,i)⟫ using pairs
  apply Classical.byContradiction
  intro bad
  obtain_dep ⟨k,kd,least⟩ := KP.mem_minimal_exists_d kp
    (show ∃ t, M.mem t D from ⟨i,(cut i).mpr ⟨hi,j,ij,bad⟩⟩)
  obtain_dep ⟨hk,y,ky,no⟩ := (cut k).mp kd
  have wo := hw.isOrdinal kp
  obtain_dep ⟨s,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hk)
  have prev l (lk : M.mem l k) a (la : ent l a f) : plus a n l :=
    Classical.byContradiction fun b => least l
      ((cut l).mpr ⟨wo.transitive k hk l lk,a,la,b⟩) lk
  have eq : y = s := by
    apply Z.1.eq_of_same_members
    intro a
    rw [rec k hk y ky a,ZF.ordinalAddition_mem_iff zf pairs (wo.mem hk) sum]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨l,lk,la⟩
      exact ⟨l,lk,prev l lk a la⟩
    rintro ⟨l,lk,la⟩
    obtain_dep ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique zf pairs n
      (wo.mem (wo.transitive k hk l lk))
    obtain_dep ⟨c,_,lc⟩ := ff.2.2 l (wo.transitive k hk l lk)
    exact ⟨l,lk,((uniq c (prev l lk c lc)).trans (uniq a la).symm) ▸ lc⟩
  exact no (eq.symm ▸ sum)

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
include Z Z' inj all hw

theoremₛ check_sum (hn : M.mem n w) (hi : M.mem i w) (sum : plus j n i) :
    N₀.IsOrdinalAddition (pairing Z') (ι j) (ι n) (ι i) := by
  have wo := hw.isOrdinal kp
  obtainₛ f,ff,graph := ⟪x ∈ w ↦ y ∈ w |
    Formula.satisfies_isOrdinalAddition_iff(y,n,x)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨y,h,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hx)
    exact ⟨y,h⟩
  case unique =>
    intro x hx y v yx vx
    obtain_dep ⟨_,_,u⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hx)
    exact (u y yx).trans (u v vx).symm
  case bound => exact fun _ _ hx yx => ZF.ordinalAddition_mem_omega zf pairs hw hn hx yx
  have nat := image_omega_kp_l ι inj all zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  refine addition_graph Z' nat (ι n) (image_function_l ι inj all ff) ?_ ((mem).mpr hi)
    ((edge i j f).mp ((graph i j).mpr ⟨hi,sum⟩))
  intro x hx y xy a
  obtain_dep ⟨l,b,lb,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all xy
  obtain ⟨hl,bl⟩ := (graph l b).mp lb
  constructor
  · intro ha
    obtain_dep ⟨c,hc,rfl⟩ := (all b a).mp ha
    rcases (ZF.ordinalAddition_mem_iff zf pairs (wo.mem hl) bl).mp hc with cn|⟨d,dl,cd⟩
    · exact .inl ((mem).mpr cn)
    exact .inr ⟨ι d,(mem).mpr dl,(edge d c f).mp
      ((graph d c).mpr ⟨wo.transitive l hl d dl,cd⟩)⟩
  rintro (an|⟨d,dl,da⟩)
  · obtain_dep ⟨c,hc,rfl⟩ := (all n a).mp an
    exact (mem).mpr ((ZF.ordinalAddition_mem_iff zf pairs (wo.mem hl) bl).mpr (.inl hc))
  obtain_dep ⟨r,c,rc,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all da
  exact (mem).mpr ((ZF.ordinalAddition_mem_iff zf pairs (wo.mem hl) bl).mpr
    (.inr ⟨r,(mem).mp dl,((graph r c).mp rc).2⟩))

theoremₛ check_attach (hn : M.mem n w) (atc : Attach_d pairs w n a x y) :
    Attach_d (pairing Z') (ι w) (ι n) (ι a) (ι x) (ι y) := by
  refine ⟨(old_agree ι inj all).mpr atc.1,?_⟩
  intro r hr s sr
  obtain_dep ⟨i,hi,rfl⟩ := (all w r).mp hr
  obtain_dep ⟨j,ji,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hi)
  have nat := image_omega_kp_l ι inj all zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  obtain_dep ⟨_,_,u⟩ := ZF.ordinalAddition_existsUnique (ZFC.models_zf_l Z') (pairing Z')
    (ι n) ((nat.isOrdinal (ZF.modelsKP (ZFC.models_zf_l Z'))).mem hr)
  rw [(u s sr).trans (u _ (check_sum Z Z' ι inj all hw hn hi ji)).symm]
  exact (mem).trans ((atc.2 i hi j ji).trans (mem).symm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
