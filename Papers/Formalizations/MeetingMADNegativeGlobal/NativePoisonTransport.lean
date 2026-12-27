import Formalizations.MeetingMADNegativeGlobal.NativeDyadicImage
import Formalizations.MeetingMADNegativeInner.DyadicRowSplit

namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Formalizations.MeetingMADNegativeInner
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
variable {w K W F Y : M.Domain}

variable (M : Structure.{u}) in
set_predicate PacketPreimage_d / packetPreimage_m (F W X Y) in M :=
  ⟪∀ p, p ∈ Y ↔ p ∈ W ∧ ∃ x ∈ X, entry_sat_l(p,x,F)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate RowSplitBound_d / rowSplitBound_m (B r h) in M using I :=
  ⟪∃ A C, (∀ x, x ∈ B ↔ x ∈ A ∨ x ∈ C) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(A,r) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(C,h)⟫

variable (M : Structure.{u}) in
set_predicate AboveActorHit_d / aboveActorHit_m (F a i B) in M :=
  ⟪∃ j ∈ B, ∃ p x, kpair_sat_l(p,i,j) ∧ entry_sat_l(p,x,F) ∧
    x ∈ a ∧ i ∈ x⟫

/- Exact local permanent menu certificate. All old menu rows, not
merely finitely many physically inspected choices, satisfy the
implication once the fixed cutoff is passed. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate MenuPoison_d / menuPoison_m (w h A F S) in M using I :=
  ⟪∃ a ∈ A, ∃ r, dyadicBudget_sat_l(w,r) ∧ ∃ t ∈ w,
    ∀ i ∈ w, i ∉ t → ∀ R d B,
      entry_sat_l(i,R,r) ∧ entry_sat_l(i,d,h) ∧ entry_sat_l(i,B,S) →
      (aboveActorHit_sat_l(F,a,i,B) ∨ rowSplitBound_sat_l(B,R,d))⟫

include Z in
theorem packet_preimage_exists (X : M.Domain) : ∃ Y, PacketPreimage_d M F W X Y := by
  obtainₛ Y,read := ⟪p ∈ W | ∃ x ∈ X, entry_sat_l(p,x,F)⟫
  exact ⟨Y,read⟩

include Z in
theorem packet_preimage_unique {X Y Y' : M.Domain}
    (a : PacketPreimage_d M F W X Y) (b : PacketPreimage_d M F W X Y') :
    Y = Y' := Z.1.eq_of_same_members _ _ (fun p => (a p).trans (b p).symm)

section Image
variable {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include Z C inj full

theorem image_packet_preimage {X Y : M.Domain}
    (pre : PacketPreimage_d M F W X Y) :
    PacketPreimage_d N (e F) (e W) (e X) (e Y) := by
  have mem {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C.1
  intro p
  constructor
  · intro hp
    obtain ⟨p₀,hp₀,rfl⟩ := (full Y p).mp hp
    obtain_dep ⟨hW,x,hx,px⟩ := (pre p₀).mp hp₀
    exact ⟨mem.mpr hW,e x,mem.mpr hx,(edge _ _ _).mp px⟩
  · rintro ⟨hp,x,hx,px⟩
    obtain ⟨p₀,hp₀,rfl⟩ := (full W p).mp hp
    obtain ⟨x₀,hx₀,rfl⟩ := (full X x).mp hx
    exact mem.mpr ((pre p₀).mpr ⟨hp₀,x₀,hx₀,(edge _ _ _).mpr px⟩)

theorem image_dyadic_section {X k i R : M.Domain}
    (sec : DyadicSection_d M X k i R) :
    DyadicSection_d N (e X) (e k) (e i) (e R) := by
  have mem {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  intro a
  constructor
  · intro ha
    obtain ⟨a₀,ha₀,rfl⟩ := (full R a).mp ha
    obtain_dep ⟨ak,p,hp,key⟩ := (sec a₀).mp ha₀
    exact ⟨mem.mpr ak,e p,mem.mpr hp,image_kpair_l e full key⟩
  · rintro ⟨ak,p,hp,key⟩
    obtain ⟨a₀,ak₀,rfl⟩ := (full k a).mp ak
    obtain ⟨p₀,hp₀,rfl⟩ := (full X p).mp hp
    obtain_dep ⟨q,key₀⟩ := pairs.total i a₀
    have eq := inj (kpair_unique_l N C.1 (image_kpair_l e full key₀) key)
    subst q
    exact mem.mpr ((sec a₀).mpr ⟨ak₀,p₀,hp₀,key₀⟩)

theorem image_dyadic_small (hw : M.IsOmega w) (nat : N.IsOmega (e w))
    (small : DyadicSmall_d pairs w K W Y) :
    DyadicSmall_d (pairing C) (e w) (e K) (e W) (e Y) := by
  have mem {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  obtain_dep ⟨sub,f,bud,fn,bound⟩ := small
  refine ⟨?_,e f,image_dyadic_budget Z C e inj full hw nat bud,
    image_function_l e inj full fn,?_⟩
  · intro p hp
    obtain ⟨p₀,hp₀,rfl⟩ := (full Y p).mp hp
    exact mem.mpr (sub p₀ hp₀)
  · intro i k r ik ir
    obtain_dep ⟨i₀,k₀,ik₀,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj full ik
    obtain_dep ⟨i₁,r₀,ir₀,eq,rfl⟩ := image_entry_pull_l kp C.1 e inj full ir
    have eq := inj eq
    subst i₁
    obtain_dep ⟨R,sec,j,bj⟩ := bound i₀ k₀ r₀ ik₀ ir₀
    exact ⟨e R,image_dyadic_section Z C e inj full sec,e j,image_injection_l e inj full bj⟩

theorem image_row_split {B r h : M.Domain}
    (bound : RowSplitBound_d pairs B r h) :
    RowSplitBound_d (pairing C) (e B) (e r) (e h) := by
  obtain ⟨U,V,un,b1,b2⟩ := bound
  obtain ⟨f,bf⟩ := b1
  obtain ⟨g,bg⟩ := b2
  refine ⟨e U,e V,?_,⟨e f,image_injection_l e inj full bf⟩,⟨e g,image_injection_l e inj full bg⟩⟩
  intro p
  constructor
  · intro hp
    obtain ⟨p₀,hp₀,rfl⟩ := (full B p).mp hp
    exact ((un p₀).mp hp₀).imp (image_member_l e inj full).mpr (image_member_l e inj full).mpr
  · intro h
    rcases h with hU | hV
    · obtain ⟨p₀,hp₀,rfl⟩ := (full U p).mp hU
      exact (image_member_l e inj full).mpr ((un p₀).mpr (.inl hp₀))
    · obtain ⟨p₀,hp₀,rfl⟩ := (full V p).mp hV
      exact (image_member_l e inj full).mpr ((un p₀).mpr (.inr hp₀))

theorem image_actor_hit {a i B : M.Domain}
    (hit : AboveActorHit_d M F a i B) : AboveActorHit_d N (e F) (e a) (e i) (e B) := by
  obtain_dep ⟨j,hj,p,x,key,px,xa,ix⟩ := hit
  have mem {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  exact ⟨e j,mem.mpr hj,e p,e x,image_kpair_l e full key,
    (image_entry_iff_l e inj full (KP.exists_pair kp) C.1 _ _ _).mp px,mem.mpr xa,mem.mpr ix⟩

/-- The entire menu certificate transfers to a later extension.
The only subset variable B is an entry in one checked menu, so no
false claim that all new infinite sets are old is used. -/
theorem image_menu_poison {h A S : M.Domain} (hw : M.IsOmega w) (nat : N.IsOmega (e w))
    (cert : MenuPoison_d pairs w h A F S) :
    MenuPoison_d (pairing C) (e w) (e h) (e A) (e F) (e S) := by
  have mem {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  obtain_dep ⟨a,ha,r,bud,t,ht,law⟩ := cert
  refine ⟨e a,mem.mpr ha,e r,image_dyadic_budget Z C e inj full hw nat bud,e t,mem.mpr ht,?_⟩
  intro i hi it R d B edges
  obtain_dep ⟨i₀,R₀,iR,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj full edges.1
  obtain_dep ⟨i₁,d₀,id₀,eq,rfl⟩ := image_entry_pull_l kp C.1 e inj full edges.2.1
  have eq := inj eq
  subst i₁
  obtain_dep ⟨i₁,B₀,iB₀,eq,rfl⟩ := image_entry_pull_l kp C.1 e inj full edges.2.2
  have eq := inj eq
  subst i₁
  exact (law i₀ (mem.mp hi) (fun h => it (mem.mpr h)) R₀ d₀ B₀ ⟨iR,id₀,iB₀⟩).imp
    (image_actor_hit Z C e inj full) (image_row_split Z C e inj full)

end Image

/-- Finite row hits in a final AD extension must be small after a
single AD tail cutoff. This consumes the literal permanent old-menu
certificate, not an arbitrary approximation to the menu. -/
theorem menu_poison_actor_small (hw : M.IsOmega w)
    (grid : DyadicGrid_d pairs w K W) (ff : M.IsSetFunctionFromTo pairs F W w)
    {h A Aold S X : M.Domain} (bh : DyadicBudget_d pairs w h)
    (mad : MadFamily_d pairs w A) (oldSub : M.MemberSubset Aold A)
    (hX : M.mem X A) (newX : ¬ M.mem X Aold)
    (cert : MenuPoison_d pairs w h Aold F S)
    (pre : PacketPreimage_d M F W X Y)
    (caught : ∀ i k B, Entry_d M i k K → DyadicSection_d M Y k i B → Entry_d M i B S) :
    DyadicSmall_d pairs w K W Y := by
  obtain_dep ⟨a,ha,r,br,t,ht,law⟩ := cert
  have ad : ¬ MeetsInf_d M w X a := fun H => newX (mad.2.2.1 X hX a (oldSub a ha) H ▸ ha)
  have finite : ∃ n, M.mem n w ∧ ∀ x, M.mem x X → M.mem x a → ¬M.mem n x := by
    classical
    apply Classical.byContradiction
    intro H
    apply ad
    intro n hn
    apply Classical.byContradiction
    intro noex
    exact H ⟨n,hn,fun x hx ha nx => noex ⟨x,hx,ha,nx⟩⟩
  obtain_dep ⟨n,hn,cut⟩ := finite
  let ord := hw.isOrdinal kp
  obtain_dep ⟨s,hs,ts,ns⟩ : ∃ s, M.mem s w ∧
      (t = s ∨ M.mem t s) ∧ (n = s ∨ M.mem n s) := by
    rcases ord.compare_eq_l Z.1 ht hn with eq | tn | nt
    · exact ⟨n,hn,.inl eq,.inl rfl⟩
    · exact ⟨n,hn,.inr tn,.inl rfl⟩
    · exact ⟨t,ht,.inl rfl,.inr nt⟩
  have sub : M.MemberSubset Y W := fun p hp => ((pre p).mp hp).1
  refine dyadic_small_of_eventually_row_split Z hw grid sub br bh hs ?_
  intro i hi is k R d ik iR id
  have it : ¬ M.mem i t := fun it => is (ts.elim (fun e => e ▸ it)
    (fun tst => (ord.mem hs).transitive t tst i it))
  have ni : n = i ∨ M.mem n i := by
    rcases ord.compare_eq_l Z.1 hs hi with eq | si | is'
    · exact ns.imp (fun e => e.trans eq) (fun l => eq ▸ l)
    · exact .inr (ns.elim (fun e => e.symm ▸ si) (fun l => (ord.mem hi).transitive s si n l))
    · exact (is is').elim
  obtain_dep ⟨B,sec⟩ := dyadic_section_exists Z Y i k
  have hitMenu := caught i k B ik sec
  rcases law i hi it R d B ⟨iR,id,hitMenu⟩ with hit | split
  · exfalso
    obtain_dep ⟨j,hj,p,x,key,px,xa,ix⟩ := hit
    obtain_dep ⟨jk,p',hp',key'⟩ := (sec j).mp hj
    have eq := kpair_unique_l M Z.1 key key'
    subst p'
    obtain_dep ⟨_,x',xx',px'⟩ := (pre p).mp hp'
    have eq := ff.1.2 p x x' px px'
    subst x'
    have xw := ff.output_mem_of_pairMember px
    exact cut x xx' xa (ni.elim (fun e => e.symm ▸ ix)
      (fun l => (ord.mem xw).transitive i ix n l))
  · obtain ⟨U,V,un,u,v⟩ := split
    exact ⟨B,U,V,sec,un,u,v⟩

/-- In the terminal extension, all old actors have actual budget
preimages, while every new actor is killed by its captured ground
menu and the permanent local certificate for that menu. -/
theorem capture_every_final_actor {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (hw : M.IsOmega w) (nat : N.IsOmega (e w))
    (grid : DyadicGrid_d pairs w K W) {h X₀ : M.Domain}
    (bh : Narrow.Budget_d pairs w h) (dh : DyadicBudget_d pairs w h)
    (family : Narrow.Tests_d pairs w X₀) (captured : Narrow.Captured_d (pairing C) (e w) (e X₀))
    {F Aold A : N.Domain} (ff : N.IsSetFunctionFromTo (pairing C) F (e W) (e w))
    (mad : MadFamily_d (pairing C) (e w) A) (oldSub : N.MemberSubset Aold A)
    (old : ∀ a, N.mem a Aold → ∃ Y, PacketPreimage_d N F (e W) a Y ∧
      DyadicSmall_d (pairing C) (e w) (e K) (e W) Y)
    (poison : ∀ S, PacketMenus.Menu_d pairs w K h S →
      MenuPoison_d (pairing C) (e w) (e h) Aold F (e S)) :
    ∀ a, N.mem a A → ∃ Y, PacketPreimage_d N F (e W) a Y ∧
      DyadicSmall_d (pairing C) (e w) (e K) (e W) Y := by
  classical
  intro a ha
  by_cases hold : N.mem a Aold
  · exact old a hold
  obtain_dep ⟨Y,pre⟩ := packet_preimage_exists C (F := F) (W := e W) a
  obtain_dep ⟨S,menu,caught⟩ := captured_hit_menu Z C e inj full hw nat grid.1 bh family captured Y
  refine ⟨Y,pre,?_⟩
  exact menu_poison_actor_small C nat (image_dyadic_grid Z C e inj full hw nat grid) ff
    (image_dyadic_budget Z C e inj full hw nat dh) mad oldSub ha hold (poison S menu) pre caught

#print axioms menu_poison_actor_small
#print axioms capture_every_final_actor
#print axioms packet_preimage_exists
#print axioms packet_preimage_unique
#print axioms image_packet_preimage
#print axioms image_dyadic_section
#print axioms image_dyadic_small
#print axioms image_row_split
#print axioms image_actor_hit
#print axioms image_menu_poison
end Formalizations.MeetingMADNegativeGlobal
