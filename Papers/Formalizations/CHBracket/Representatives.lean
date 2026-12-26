import Formalizations.CHBracket.LocalChart

/-!
# Simultaneous vertex representatives of the reading

Only individual condition cones need representatives. Different
representatives need not be disjoint as sets. At each finite decision
we remove their pairwise null overlaps before reading the word.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable {V : Type} {h : Measure V (Full D)}

namespace Plan

theorem represent_word (cones : HasCones h) (p : Full D) (i : Λ) (n : ℕ) :
    ∃ w : V → Word n, ∀ a : Word n, Holds h (p.part {i} (fun _ => a)) (fun x => w x = a) := by
  let partAt (a : Word n) := p.part {i} (fun _ => a)
  choose r hr using fun a => cones (partAt a)
  let read (x : V) := if e : ∃ a, x ∈ r a then e.choose else default
  refine ⟨read,fun a => ?_⟩
  have self : Holds h (partAt a) (fun x => x ∈ r a) := (hr a).ge
  have others (b : Word n) : Holds h (partAt a) (fun x => x ∈ r b → a = b) := by
    by_cases e : a = b
    · exact Holds.all fun _ _ => e
    have ne : cone (partAt a) ⊓ cone (partAt b) = ⊥ := by
      by_contra nz
      exact separate (p := p) (S := {i}) (w := fun _ => a) (v := fun _ => b)
        (Finset.mem_singleton_self _) e (cone_compat.mp nz)
    have out : Holds h (partAt a) (fun x => x ∉ r b) := by
      change cone (partAt a) ≤ h (r b)ᶜ
      rw [map_compl',hr]
      exact le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr ne.le)
    exact out.mono fun _ l u => (l u).elim
  refine (self.and (Holds.finite others)).mono fun x e => ?_
  have ex : ∃ b, x ∈ r b := ⟨a,e.1⟩
  unfold read
  rw [dite_eq_left ex]
  exact (e.2 _ ex.choose_spec).symm

theorem represent_bits (cones : HasCones h) (p : Full D) :
    ∃ b : V → A Λ, ∀ q : Cone p, ∀ i k d, (∀ x, pull q.property x i k = d) →
      Holds h q.val (fun j => b j i k = d) := by
  choose w hw using fun i k => represent_word cones p i (k+1)
  refine ⟨fun j i k => w i k j ⟨k,Nat.lt_succ_self k⟩,fun q i k d fixed => ?_⟩
  apply Holds.of_dense
  intro t l
  obtain ⟨r,le,u,sub⟩ := predense (l.trans q.property) {i} (k+1)
  let a := u i
  have eq : r ≤ p.part {i} (fun _ => a) := by
    apply sub.trans
    exact (part_congr (p := p) (S := {i}) (u := u) (v := fun _ => a)
      (fun j e => by rw [Finset.mem_singleton.mp e])).le
  refine ⟨r,le,((hw i k a).down eq).mono fun j hj => ?_⟩
  have digit := fits_of_part eq default i (Finset.mem_singleton_self _)
  rw [pull_comp (le.trans l) q.property] at digit
  exact (congrFun (hj.trans digit.symm) ⟨k,Nat.lt_succ_self k⟩).trans (fixed _)

end Plan

namespace Coordinates
open Plan
variable [OrderBot Λ]

theorem trace (K : Coordinates Λ) (cones : HasCones h) (p : Full D) :
    Nonempty (Trace h (window p) (K.chart p)) := by
  obtain ⟨U,hU⟩ := cones p
  obtain ⟨b,hb⟩ := represent_bits cones p
  refine ⟨⟨(· ∈ U),fun i => K.view (b i),?_,K.closed p,?_⟩⟩
  · intro r hr
    have l : cone r ≤ cone p := le_trans hr hU.le
    obtain ⟨t,tr,tp⟩ := (cone_compat (p := r) (q := p)).mp (by
      rw [inf_eq_left.mpr l]; exact cone_pos _)
    exact ⟨⟨t,tp⟩,tr⟩
  intro q z n inside
  have active : Holds h q.val (fun i => i ∈ U) :=
    (cone_mono (mem_Iic.mp q.property)).trans_eq hU.symm
  have first (k : Fin n) : Holds h q.val (fun i => b i ⊥ k.val = z.1 k.val) :=
    hb q _ _ _ (fun x => (inside _ (mem_range_self x)).1.symm _ k.isLt)
  have more (k : Fin n) :
      Holds h q.val (fun i => b i (K.schedule k).val (K.code k).2 = z.2 k.val) :=
    hb q _ _ _ (fun x => (inside _ (mem_range_self x)).2.symm _ k.isLt)
  exact (active.and ((Holds.finite first).and (Holds.finite more))).mono fun _ e =>
    ⟨e.1,(fun k l => (e.2.1 ⟨k,l⟩).symm),(fun k l => (e.2.2 ⟨k,l⟩).symm)⟩

end Coordinates

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
