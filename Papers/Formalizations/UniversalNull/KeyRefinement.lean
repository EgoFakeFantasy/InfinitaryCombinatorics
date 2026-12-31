import Formalizations.UniversalNull.CompatibleRead
import Formalizations.UniversalNull.UnarySection

/-! Every new positive random section admits a positive part on a
single key. Once the key is fixed, any prescribed old prefix length
can be imposed locally, with a prefix from the ground. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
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
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
open RandomInput Guardrail.Prediction
variable {o ξ η θ r₀ r₁ a₀ a₁ : M.Domain}
local_alias "low" => Below_d M D V D
local_alias "full" => M.IsPowerSetOf

include Z in
theoremₛ refine_key (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (hr : M.mem r D) :
    ∃ k n v, M.mem k w ∧ M.mem n w ∧ M.SuccessorOf n k ∧ M.mem v D ∧
      ent v r V ∧ ∀ y, M.mem y v → Agree_d M n k y := by
  have py := random.2.1.1
  obtain ⟨mr,pos⟩ := (random.1 r).mp hr
  obtain_dep ⟨k,hk,n,hn,sn,X,pull,nx⟩ := Prefix.positive_key Z hw py mr.1 pos
  obtain_dep ⟨C,cyl⟩ := tube Z P n k
  obtainₛ v,cut := ⟪y ∈ r | y ∈ C⟫
  have mv := measurable_inter Z hw py mr (meas_open Z hw py (open_of_clopen
    (clopen_tube hn cyl))) cut
  have positive : ¬ Null_d pairs w P v := by
    intro nul
    apply nx
    apply Prefix.pull_null Z hw py hn nul
    intro x
    rw [pull x]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨y,yr,xy⟩
      exact ⟨y,(cut y).mpr ⟨yr,(cyl y).mpr ⟨mr.1 y yr,xy.1⟩⟩,xy⟩
    rintro ⟨y,yv,xy⟩
    exact ⟨y,((cut y).mp yv).1,xy⟩
  have hv := (random.1 v).mpr ⟨mv,positive⟩
  exact ⟨k,n,v,hk,hn,sn,hv,(random.2.1.2.2.2.1 v hv r hr).mpr
    (fun y h => ((cut y).mp h).1),fun y h => ((cyl y).mp ((cut y).mp h).2).2⟩

variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all

include Z Z' inj all in
theoremₛ old_center (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    {P' D' V' r' : N₁.Domain} (random : Full_d (pairing Z') (ι w) P' D' V')
    (hr : N₁.mem r' D') (hl : M.mem l w) :
    ∃ a U, M.mem a P ∧ (∃ x, N₁.mem x r' ∧ Agree_d N₁ (ι l) x (ι a)) ∧ Tube_d M P l a U ∧
      ∃ v, Entry_d N₁ v r' V' ∧ InsideTree_d N₁ D' (ι w) (ι U) v := by
  have law := checked_law Z Z' ι inj all hw py
  have power := random.2.1.1
  have li := (mem).mpr hl
  obtain ⟨mr,pos⟩ := (random.1 r').mp hr
  obtain_dep ⟨L,v,cl,meet,big,fixed⟩ := Guardrail.Random.fixed_prefix Z' law.1 power li mr.1 pos
  have hv := (random.1 v).mpr ⟨measurable_inter Z' law.1 power mr
    (meas_open Z' law.1 power (open_of_clopen cl)) meet,big⟩
  have vr : N₁.MemberSubset v r' := fun x h => ((meet x).mp h).1
  have hit : ∃ x, N₁.mem x v := by
    apply Classical.byContradiction
    intro no
    exact big (CantorMass.singleton Z' law.1 power ((power (ι w)).mpr (fun _ h => h))
      (fun x hx => (no ⟨x,hx⟩).elim))
  obtain_dep ⟨x,hx⟩ := hit
  have dense := (law.2 P' power).1
  obtain_dep ⟨b,hb,xb⟩ := dense.2 x (mr.1 x (vr x hx)) (ι l) li
  obtain_dep ⟨a,ha,rfl⟩ := (all P b).mp hb
  obtain_dep ⟨U,cyl⟩ := tube Z P l a
  refine ⟨a,U,ha,⟨x,vr x hx,xb⟩,cyl,v,(random.2.1.2.2.2.1 v hv r' hr).mpr vr,hv,?_⟩
  obtain_dep ⟨W,exp⟩ := RandomInput.expand Z' (ι w) P' (ι U)
  have dec : Decided_d M P U l :=
    fun u hu y hy uy => (cyl y).mpr ⟨hy,link ((cyl u).mp hu).2 uy⟩
  intro y hy
  have yes := (expand_at Z' law.1 dense exp li (check_decided ι inj all dec)
    (mr.1 y (vr y hy))).mpr ⟨ι a,(mem).mpr ((cyl a).mpr ⟨ha,agree_self l a⟩),
      link (fixed y hy x hx) xb⟩
  exact ((exp y).mp yes).2

include Z Z' inj all in
theoremₛ old_tube (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    {P' D' V' r' : N₁.Domain} (random : Full_d (pairing Z') (ι w) P' D' V')
    (hr : N₁.mem r' D') (hl : M.mem l w) (sub : M.MemberSubset n l)
    (key : ∀ x, N₁.mem x r' → Agree_d N₁ (ι n) (ι k) x) :
    ∃ a U, M.mem a P ∧ Agree_d M n k a ∧ Tube_d M P l a U ∧
      ∃ v, Entry_d N₁ v r' V' ∧ InsideTree_d N₁ D' (ι w) (ι U) v := by
  obtain_dep ⟨a,U,ha,⟨x,hx,xb⟩,cyl,inside⟩ := old_center Z Z' ι inj all hw py random hr hl
  have ka := (old_agree ι inj all).mp (link (key x hx) (trim ((subset_iff ι inj all).mpr sub) xb))
  exact ⟨a,U,ha,ka,cyl,inside⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
