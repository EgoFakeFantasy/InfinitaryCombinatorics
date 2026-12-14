import InfinitaryCombinatorics.Forcing.StemDigit

/-! Every function in the earlier completion receives a permanent
promise. In the opposite direction, a fresh digit can still be chosen
arbitrarily large above any earlier digit. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] {R : ℕ → ℕ → Prop} (C : Presentation I R)

def Earlier (i : I) (v : ℕ → ℕ → C.Algebra) := ∀ n a, v n a ∈ range (C.inc i)

private theorem pull_partition {B D : Type} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra D]
    {f : ℕ → ℕ → B} {v : ℕ → ℕ → D} (e : CompleteLatticeHom B D)
    (inj : Function.Injective e) (hv : PartitionName v)
    (h : ∀ n a, e (f n a) = v n a) : PartitionName f := by
  refine ⟨fun n => inj ?_,fun n a b ne => inj ?_⟩
  · simp only [map_iSup,h,map_top,hv.1]
  · rw [map_inf,h,h,map_bot,hv.2 n a b ne]

theorem decode {i : I} {v : ℕ → ℕ → C.Algebra}
    (hv : PartitionName v) (old : C.Earlier i v) :
    ∃ w : Reals (C.earlier i), ∀ n a, C.inc i (w.val n a) = v n a := by
  choose f h using old
  have inj : Function.Injective (C.inc i) := (C.projection i).injective
  exact ⟨⟨f,pull_partition (C.inc i) inj hv h⟩,h⟩

theorem meets {i : I} {v : ℕ → ℕ → C.Algebra} (hv : PartitionName v)
    (old : C.Earlier i v) :
    tailValue (fun _ => R) v (C.real i) = ⊤ := by
  obtain ⟨w,h⟩ := C.decode hv old
  obtain ⟨e,sur,spec⟩ := C.interp i
  obtain ⟨j,rfl⟩ := sur w
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr fun q _ => ?_
  obtain ⟨r,rq,mem⟩ := C.promise i q j
  refine ⟨r,rq,C.len i r,le_iInf fun n => le_iInf fun hn => le_iInf fun a =>
    le_iInf fun b => le_iInf fun bad => le_compl_iff_disjoint_right.mpr
      (disjoint_iff.mpr ?_)⟩
  by_contra nz
  obtain ⟨_,⟨t,rfl⟩,l⟩ := cone_dense.2 _ nz
  have compat := (cone_compat (p := t) (q := r)).mp
    (fun z => cone_pos t (bot_unique ((le_inf le_rfl (l.trans inf_le_left)).trans_eq z)))
  obtain ⟨u,ut,ur⟩ := compat
  have pos : cone u ⊓ C.real i n b ≠ ⊥ := fun z => cone_pos u
    (bot_unique ((le_inf le_rfl ((cone_mono ut).trans
      (l.trans (inf_le_right.trans inf_le_right)))).trans_eq z))
  obtain ⟨s,su,k,eq⟩ := PrefixNames.read _ _ (C.stable i) pos
  have req := (C.ext.mp (su.trans ur) i (mem_univ i)).2.2.2 n hn k j mem
  have hit := (spec _ _ _ _).mp req
  have dec : cone s ≤ v n a :=
    (cone_mono (su.trans ut)).trans (l.trans (inf_le_right.trans inf_le_left))
  rw [← h] at dec
  have val := (C.projection i).cone_embed.mp dec
  have ok := event_of_compatible (e j).property
    (fun z => cone_pos _ (bot_unique ((le_inf le_rfl val).trans_eq z))) hit
  exact bad (eq ▸ ok)

theorem escape (large : Stem.AllowsLarge R) {i : I} {v : ℕ → ℕ → C.Algebra}
    (hv : PartitionName v) (old : C.Earlier i v)
    (S : ℕ → ℕ → Prop) (f : ℕ → ℕ)
    (free : ∀ b m, ∃ a > m, ¬ S (f a) b) :
    tailValue (fun _ => S) (mapName (fun _ => f) (C.real i)) v = ⊥ := by
  obtain ⟨w,h⟩ := C.decode hv old
  refine iSup_eq_bot.mpr fun k => cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨r,rp,kr⟩ := C.extend large i p k
  let n := C.len i r
  let y := cond (C.earlier i) (raw r)
  have full : cone y ≤ ⨆ b, w.val n b := le_top.trans (w.property.1 _).ge
  obtain ⟨z,zy,b,zb⟩ := cone_le_iSup_iff.mp full _ le_rfl
  obtain ⟨t,tr,tz,eq⟩ := C.graft C.final_eq i r z zy
  have tv : cone t ≤ v n b := by
    rw [← h]
    exact (C.projection i).cone_embed.mpr ((cone_mono tz).trans zb)
  obtain ⟨m,hits⟩ := C.append large i t
  obtain ⟨a,gt,bad⟩ := free b m
  obtain ⟨q,qt,_,val⟩ := hits a gt
  have e : C.len i t = n := congrArg (fun c : Cell I => c.1.1) eq
  rw [e] at val
  have val' := val.trans (le_mapName (E := fun _ => ℕ) (fun _ => f) (C.real i) n a)
  have no := (cone_mono (qt.trans (tr.trans rp))).trans (l.trans
    ((iInf_le _ n).trans ((iInf_le _ kr).trans ((iInf_le _ (f a)).trans
      ((iInf_le _ b).trans (iInf_le _ bad))))))
  exact cone_pos q (bot_unique ((le_inf (le_inf val' ((cone_mono qt).trans tv)) no).trans
    inf_compl_eq_bot.le))

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration
