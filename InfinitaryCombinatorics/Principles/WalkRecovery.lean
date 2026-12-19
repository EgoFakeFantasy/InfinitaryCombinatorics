import InfinitaryCombinatorics.Principles.WalkSplice
import Mathlib.Order.Lattice.Nat

/-! Recover an intermediate vertex from two endpoints. Read the longest
prefix of the full lower trace which is itself the full lower trace of
a walk starting at the smaller endpoint. The next cut separates the
two walks. This uses only finite traces, with no elementary submodel. -/
namespace InfinitaryCombinatorics.WalkRows
open Set
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] (W : WalkRows X)
noncomputable section

theorem full_cons {i z : X} (h : i < z) :
    W.fullLower i z = W.cutSup i z :: W.fullLower i (W.step h) := by
  rw [fullLower,W.upper_cons h,List.map_cons]
  rfl

theorem full_nil {i z : X} (h : z ≤ i) : W.fullLower i z = [] := by
  simp [fullLower,W.upper_nil h]

theorem full_lt {i j z : X} : W.Stable i j z ↔ ∀ t ∈ W.fullLower j z, t < i := by
  simp [Stable,fullLower]

/-- If the whole walk to a is reproduced, its next recorded cut cannot
exceed a. For a higher target b, equality of the cuts would force the
same steps all the way down to a. -/
theorem next_cut_le {a b x v : X} {l : List X} (ax : a ≤ x) (ok : W.Stable a a x)
    (eq : W.fullLower b x = W.fullLower a x ++ v :: l) : v ≤ a := by
  by_cases ba : b ≤ a
  · have m : v ∈ W.fullLower b x := by rw [eq]; simp
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    exact (W.cutSup_le _ _).trans ba
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases xb : x ≤ b
    · rw [W.full_nil xb] at eq
      simp at eq
    have bx := lt_of_not_ge xb
    have ab := lt_of_not_ge ba
    have lt := ab.trans bx
    rw [W.full_cons bx,W.full_cons lt,List.cons_append] at eq
    obtain ⟨head,tail⟩ := List.cons.inj eq
    unfold Stable at ok
    rw [W.upper_cons lt] at ok
    have same := W.step_stable ab.le bx (head.trans_lt (ok _ List.mem_cons_self))
    rw [← same] at tail
    exact ih _ (W.step_lt lt) (W.step_mem lt).2
      (fun _ m => ok _ (List.mem_cons_of_mem _ m)) tail

def matchLengths (x z : X) : Set ℕ :=
  {n | ∃ b, W.fullLower b x <+: W.fullLower x z ∧ (W.fullLower b x).length = n}

def recover (x z : X) : X :=
  ((W.upper x z).drop (sSup (W.matchLengths x z))).headD x

theorem recover_eq {a x d z : X} (ax : a ≤ x) (xd : x < d) (dz : d ≤ z)
    (ok : W.Stable a a x) (stable : W.Stable x d z)
    (same : W.fullLower a x = W.fullLower d z) (gap : a < W.cutSup x d) :
    W.recover x z = d := by
  let p := W.fullLower d z
  have eq : W.fullLower x z = p ++ W.cutSup x d :: W.fullLower x (W.step xd) := by
    rw [W.full_splice xd.le dz stable,W.full_cons xd]
  have high : IsGreatest (W.matchLengths x z) p.length := by
    refine ⟨⟨a,?_,congrArg List.length same⟩,?_⟩
    · rw [same,eq]
      exact ⟨_,rfl⟩
    rintro _ ⟨b,pref,rfl⟩
    by_contra! longer
    have pre : p ++ [W.cutSup x d] <+: W.fullLower x z := by
      exact ⟨W.fullLower x (W.step xd),by simp [eq]⟩
    obtain ⟨l,el⟩ := List.prefix_of_prefix_length_le pre pref (by simpa using longer)
    apply gap.not_ge
    apply W.next_cut_le (b := b) (l := l) ax ok
    simpa only [same,List.append_assoc,List.singleton_append] using el.symm
  have plen : p.length = (W.upper d z).length := by simp [p,fullLower]
  rw [recover,high.csSup_eq,plen,W.upper_splice xd.le dz stable,List.drop_left,W.upper_cons xd]
  rfl

end
end InfinitaryCombinatorics.WalkRows
