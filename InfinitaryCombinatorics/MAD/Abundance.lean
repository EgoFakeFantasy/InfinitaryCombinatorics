import InfinitaryCombinatorics.MAD.CompleteSeparation
import InfinitaryCombinatorics.MAD.Spectrum

/-! Every positive set contains continuum many whole members of a
completely separable MAD family. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

theorem CompletelySeparable.many (h : CompletelySeparable A) (hs : ¬ InIdeal A s) :
    #{a ∈ A | a ⊆ s} = 𝔠 := by
  classical
  have htr := (TBE.MADSlicing.positive_iff h.mad s).mpr hs
  let e := htr.natEmbedding (TBE.MADSlicing.support A s)
  let a (n : ℕ) := (e n).val
  have inj : Function.Injective a := Subtype.val_injective.comp e.injective
  have ha (n) : a n ∈ A := (e n).property.1
  have had (n m) (ne : n ≠ m) : (a n ∩ a m).Finite :=
    h.1.2.2 _ (ha n) _ (ha m) (inj.ne ne)
  let u (n) := (a n ∩ s) ∩ partitionPart a n
  have hi (n) : (u n).Infinite := by
    apply ((e n).property.2.diff (partitionPart_almostEqual a had n).2).mono
    exact (fun _ hx => ⟨hx.1,not_not.mp fun he => hx.2 ⟨hx.1.1,he⟩⟩)
  choose x hx using fun n => (hi n).nonempty
  let v (n) := u n \ {x n}
  let piece (t : Set ℕ) := ⋃ n ∈ t, v n
  have sub (t) : piece t ⊆ s := by
    intro z hz
    obtain ⟨n,_,he⟩ := mem_iUnion₂.mp hz
    exact he.1.1.2
  have miss (n t) : x n ∉ piece t := by
    intro hz
    obtain ⟨m,_,he⟩ := mem_iUnion₂.mp hz
    by_cases eq : n = m
    · exact he.2 (congrArg x eq)
    exact disjoint_left.mp (partitionPart_disjoint a eq) (hx n).2 he.1.2
  obtain ⟨M,hm,hm'⟩ := spectrum_max.1
  have pos (t : M) : ¬ InIdeal A (piece t.val) := by
    intro hj
    apply (hm.1.2.1 _ t.property).image inj.injOn
    apply (ideal_traces_finite h.1.2 hj).subset
    rintro _ ⟨n,hn,rfl⟩
    exact ⟨ha n,((hi n).diff (finite_singleton (x n))).mono
      fun _ hy => ⟨mem_iUnion₂.mpr ⟨n,hn,hy⟩,hy.1.1.1⟩⟩
  choose b hb he using fun t : M => h.2 _ (pos t)
  let f (t : M) : {a ∈ A | a ⊆ s} := ⟨b t,hb t,(he t).trans (sub t.val)⟩
  have hf : Function.Injective f := by
    intro t w hw
    have eq : b t = b w := congrArg Subtype.val hw
    by_contra ne
    have ht := hm.1.2.2 _ t.property _ w.property (fun e => ne (Subtype.ext e))
    have sm (n) : (b t ∩ a n).Finite :=
      h.1.2.2 _ (hb t) _ (ha n) (fun e => miss n t.val
        (he t (show x n ∈ b t from e.symm ▸ (hx n).1.1)))
    apply h.1.2.1 _ (hb t)
    apply (ht.biUnion (fun n _ => sm n)).subset
    intro z hz
    obtain ⟨n,hn,hn'⟩ := mem_iUnion₂.mp (he t hz)
    obtain ⟨m,hm,hm''⟩ := mem_iUnion₂.mp (he w (eq ▸ hz))
    have en : n = m := by
      by_contra hh
      exact disjoint_left.mp (partitionPart_disjoint a hh) hn'.1.2 hm''.1.2
    subst m
    exact mem_iUnion₂.mpr ⟨n,⟨hn,hm⟩,hz,hn'.1.1.1⟩
  exact le_antisymm ((mk_le_mk_of_subset (sep_subset _ _)).trans
    (spectrum_bounds ⟨_,h.mad,rfl⟩).2) (hm'.ge.trans (mk_le_of_injective hf))

theorem CompletelySeparable.card (h : CompletelySeparable A) : #A = 𝔠 := by
  simpa using h.many (ideal_proper_of_infinite_ad h.1)

end InfinitaryCombinatorics.MADTheory
