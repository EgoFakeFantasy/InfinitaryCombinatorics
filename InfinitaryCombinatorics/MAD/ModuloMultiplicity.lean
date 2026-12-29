import InfinitaryCombinatorics.MAD.ModuloRecursion
import InfinitaryCombinatorics.MAD.ModuloSupportOrder
import InfinitaryCombinatorics.MAD.Galvin
import InfinitaryCombinatorics.MAD.Spectrum

/-! As in the ordinary complete-separability argument in MAD.Abundance,
use almost disjoint sets of indices to obtain distinct witnesses. Here
the finite-support criterion handles covers modulo J. -/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)} {X : Set ℕ}

/-- Every generated-positive set contains continuum many whole members.
Admissibility permits removing one point per row to exclude the original
members from the possible witnesses. -/
theorem CompletelySeparableMod.many (h : CompletelySeparableMod J A) (hj : Admissible J)
    (hx : Positive (generatedMod J A) X) : #{a ∈ A | a ⊆ X} = 𝔠 := by
  classical
  have had : ADMod J A := h.2.1.1
  have tr : (supportMod J A X).Infinite := fun hf => hx ((h.2.1.generatedMod_small_iff X).mpr hf)
  let e := tr.natEmbedding (supportMod J A X)
  let a (n : ℕ) := (e n).val
  have inj : Function.Injective a := Subtype.val_injective.comp e.injective
  have ha (n) : a n ∈ A := (e n).property.1
  have subA (s : Set ℕ) : a '' s ⊆ A := image_subset_iff.mpr fun n _ => ha n
  let u (n : ℕ) := (X ∩ a n) \ ⋃₀ (a '' Iio n)
  have pos (n : ℕ) : Positive J (u n) := by
    intro hs
    have hit : a n ∈ supportMod J A (X ∩ a n) :=
      ⟨ha n,fun sm => (e n).property.2 (J.subset_small sm fun _ hy => ⟨hy,hy.2⟩)⟩
    obtain ⟨k,hk,he⟩ := had.supportMod_subset_of_small (s := X ∩ a n)
      ((finite_Iio n).image a) (subA _) hs hit
    exact (Nat.ne_of_lt hk) (inj he)
  have dis {n m : ℕ} (ne : n ≠ m) : Disjoint (u n) (u m) := by
    apply disjoint_left.mpr
    intro z hn hm
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact hm.2 ⟨a n,⟨n,lt,rfl⟩,hn.1.2⟩
    · exact hn.2 ⟨a m,⟨m,lt,rfl⟩,hm.1.2⟩
  choose x hx' using fun n => ((pos n).infinite hj).nonempty
  let v (n : ℕ) := u n \ {x n}
  have vp (n) : Positive J (v n) := (pos n).minus (hj.2 _)
  let piece (s : Set ℕ) := ⋃ n ∈ s, v n
  have sub (s) : piece s ⊆ X := by
    intro z hz
    obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp hz
    exact hn.1.1.1
  have miss (n s) : x n ∉ piece s := by
    intro hz
    obtain ⟨m,_,hm⟩ := mem_iUnion₂.mp hz
    by_cases eq : n = m
    · exact hm.2 (congrArg x eq)
    exact disjoint_left.mp (dis eq) (hx' n) hm.1
  obtain ⟨M,hm,card⟩ := spectrum_max.1
  have large (t : M) : Positive (generatedMod J A) (piece t.val) := by
    intro hs
    apply (hm.1.2.1 _ t.property).image inj.injOn
    apply (had.supportMod_finite (s := piece t.val) hs).subset
    rintro _ ⟨n,hn,rfl⟩
    exact ⟨ha n,fun sm => vp n (J.subset_small sm fun _ hy =>
      ⟨mem_iUnion₂.mpr ⟨n,hn,hy⟩,hy.1.1.2⟩)⟩
  choose b hb he using fun t : M => h.2.2 _ (large t)
  let f (t : M) : {a ∈ A | a ⊆ X} := ⟨b t,hb t,(he t).trans (sub t.val)⟩
  have hf : Function.Injective f := by
    intro t w hw
    have eq : b t = b w := congrArg Subtype.val hw
    by_contra ne
    have fin := hm.1.2.2 _ t.property _ w.property (fun e => ne (Subtype.ext e))
    have cover : J.Small (· ∈ (b t \ ⋃₀ (a '' (t.val ∩ w.val)) : Set ℕ)) := by
      apply J.subset_small J.empty_small
      rintro z ⟨hz,out⟩
      obtain ⟨n,hn,hn'⟩ := mem_iUnion₂.mp (he t hz)
      obtain ⟨m,hw,hw'⟩ := mem_iUnion₂.mp (he w (eq ▸ hz))
      have en : n = m := by
        by_contra diff
        exact disjoint_left.mp (dis diff) hn'.1 hw'.1
      subst m
      exact out ⟨a n,⟨n,⟨hn,hw⟩,rfl⟩,hn'.1.1.2⟩
    have hit : b t ∈ supportMod J A (b t) :=
      ⟨hb t,by rw [inter_self]; exact had.1 _ (hb t)⟩
    obtain ⟨n,_,hn⟩ := had.supportMod_subset_of_small (s := b t) (fin.image a) (subA _) cover hit
    exact miss n t.val (he t (show x n ∈ b t from hn ▸ (hx' n).1.2))
  refine le_antisymm ?_ (card.ge.trans (mk_le_of_injective hf))
  simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le {a ∈ A | a ⊆ X}

theorem CompletelySeparableMod.card (h : CompletelySeparableMod J A) (hj : Admissible J) :
    #A = 𝔠 := by
  have pos : Positive (generatedMod J A) univ := h.2.1.1.generatedMod_proper h.1
  simpa using h.many hj pos

end InfinitaryCombinatorics.MADTheory
