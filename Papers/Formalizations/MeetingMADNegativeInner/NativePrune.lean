import MillerCone
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail

/-!
# Native pruning above a finite-sequence trunk

The finite alphabet can be arbitrary (in particular finite packet
objects rather than naturals). Every surviving successor is the exact
old successor satisfying the requested good/bad marker, with no
external recursion on the model's finite lengths.
-/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {w D S T G s : M.Domain}

theoremₛ native_prefix_compare (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S) {x y z}
    (hx : M.mem x S) (hy : M.mem y S) (hz : M.mem z S)
    (xz : M.MemberSubset x z) (yz : M.MemberSubset y z) :
    M.MemberSubset x y ∨ M.MemberSubset y x := by
  obtain_dep ⟨n,hn,fx⟩ := (space x).mp hx
  obtain_dep ⟨m,hm,fy⟩ := (space y).mp hy
  obtain_dep ⟨_,_,fz⟩ := (space z).mp hz
  exact ds_prefix_compare_l pairs Z.1 (hw.isOrdinal kp) hn hm fx fy fz.1 xz yz

theoremₛ native_child_contains (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S) {s u a z}
    (hz : M.mem z S) (su : Fseq_end_d pairs w u s a)
    (notSub : ¬ M.MemberSubset z s)
    (comp : M.MemberSubset z u ∨ M.MemberSubset u z) : M.MemberSubset u z := by
  classical
  rcases comp with zu | uz
  · obtain_dep ⟨n,hn,fz⟩ := (space z).mp hz
    have witness : ∃ p, M.mem p z ∧ ¬ M.mem p s := by
      apply Classical.byContradiction
      exact fun h => notSub (fun p hp => Classical.byContradiction (fun h' => h ⟨p,hp,h'⟩))
    obtain_dep ⟨p,hp,bad⟩ := witness
    obtain_dep ⟨i,x,pair⟩ := fz.1.1 p hp
    obtain_dep ⟨j,k,ext⟩ := su
    have edge := Fseq_end_d.entries_l pairs Z.1
      (show Fseq_end_d pairs w u s a from ⟨j,k,ext⟩) ext.prefix_sequence.2.2.2
    rcases (edge i x).mp ⟨p,pair,zu p hp⟩ with old | ⟨rfl,rfl⟩
    · obtain_dep ⟨q,hq,qs⟩ := old
      exact (bad (((pairs).unique pair hq).symm ▸ qs)).elim
    · intro r hr
      obtain_dep ⟨l,y,hy⟩ := ext.source.2.2.1.1 r hr
      rcases (edge l y).mp ⟨r,hy,hr⟩ with old | ⟨rfl,rfl⟩
      · obtain_dep ⟨q,hq,qs⟩ := old
        have il := (ext.prefix_sequence.2.2.2 l).mpr ⟨y,q,hq,qs⟩
        have hi := fz.input_mem_of_pairMember (show M.PairMember pairs i x z from ⟨p,pair,hp⟩)
        obtain_dep ⟨b,_,lb⟩ := fz.2.2 l (((hw.isOrdinal kp).mem hn).transitive i hi l il)
        obtain_dep ⟨v,code,hv⟩ := lb
        have same := ext.source.2.2.1.2 l b y ⟨v,code,zu v hv⟩ ⟨r,hy,hr⟩
        subst b
        exact (pairs).unique code hy ▸ hv
      · exact (pairs).unique pair hy ▸ hp
  · exact uz

variable (M : Structure.{u}) in
set_predicate NativeAvoid_d / nativeAvoid_m (T G s x) in M :=
  ⟪(x ⊆ s ∨ s ⊆ x) ∧ ∀ v ∈ T, s ⊆ v → v ⊆ x → v ∉ G⟫

/-- Exact cut of a tree by a good-node barrier, retaining all and only
bad successor nodes above the chosen literal trunk. -/
theoremₛ native_prune_avoid (hw : M.IsOmega w)
    (space : Fseq_space_d pairs w D S) (tree : Tree_d (M := M) S T)
    (hs : M.mem s T) (bad : ¬ M.mem s G) :
    ∃ Q, Tree_d (M := M) S Q ∧ M.MemberSubset Q T ∧ M.mem s Q ∧
      (∀ x, M.mem x Q ↔ M.mem x T ∧ NativeAvoid_d M T G s x) ∧
      ∀ x, M.mem x Q → M.MemberSubset s x → ∀ a u,
        Fseq_end_d pairs w u x a → M.mem u T →
          (M.mem u Q ↔ ¬ M.mem u G) := by
  obtainₛ Q,cut := ⟪x ∈ T | NativeAvoid_d(T,G,s,x)⟫
  have sub : M.MemberSubset Q T := fun x hx => ((cut x).mp hx).1
  have treeQ : Tree_d (M := M) S Q := by
    refine ⟨fun x hx => tree.1 x (sub x hx),?_⟩
    intro x hx v vs vx
    obtain ⟨xt,comp,avoid⟩ := (cut x).mp hx
    refine (cut v).mpr ⟨tree.2 x xt v vs vx,?_,fun y hy sy yv => avoid y hy sy
      (fun a ha => vx a (yv a ha))⟩
    rcases comp with xs | sx
    · exact Or.inl (fun a ha => xs a (vx a ha))
    exact native_prefix_compare Z hw space vs (tree.1 s hs) (tree.1 x xt) vx sx
  have sq : M.mem s Q := (cut s).mpr ⟨hs,Or.inl (fun _ h => h),fun v _ sv vs =>
    fun vg => bad ((Z.1.eq_of_same_members v s (fun x => ⟨vs x,sv x⟩)) ▸ vg)⟩
  refine ⟨Q,treeQ,sub,sq,cut,?_⟩
  intro x xq sx a u ext ut
  have xu : M.MemberSubset x u := Fseq_end_d.subset_l pairs ext
  constructor
  · intro uq
    exact ((cut u).mp uq).2.2 u ut (fun y hy => xu y (sx y hy)) (fun _ h => h)
  intro ubad
  refine (cut u).mpr ⟨ut,Or.inr (fun y hy => xu y (sx y hy)),?_⟩
  intro v vt sv vu
  by_cases vx : M.MemberSubset v x
  · exact ((cut x).mp xq).2.2 v vt sv vx
  have uv := native_child_contains Z hw space (tree.1 v vt) ext vx (Or.inl vu)
  intro vg
  exact ubad ((Z.1.eq_of_same_members v u (fun y => ⟨vu y,uv y⟩)) ▸ vg)

#print axioms native_prune_avoid
#print axioms native_child_contains
end Formalizations.MeetingMADNegativeInner
