import InfinitaryCombinatorics.PCF.OmittedCutAnchor

/-!
# Cross-target tests and global finite exceptions on the selected support
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

/-- j and i vary independently. No countable completeness of K
is used; each test is a separate eventual assertion. -/
theorem SharedCutAnchor.cross (z : SharedCutAnchor k μ G E p j a)
    (h : CutRowData k μ G C) :
    ∃ K, CutLaw E j K ∧ ∀ i, SharedCutAnchor k μ G E p i a →
      ∀ n ≥ a, K.Eventually fun l => (l,n+1) ∉ G (horizontalRow k 0 i) := by
  obtain ⟨K,hK,hp⟩ := z.anchor
  refine ⟨K,hK,fun i hi n hn => ?_⟩
  exact (hK.ultra.eventually_or_eventually_not
    (fun l => (l,n+1) ∈ G (horizontalRow k 0 i))).resolve_left
    (fun he => hi.avoid n hn (hp n _ (h.singular.isSuccLimit.succ_lt hi.below) he))

theorem shared_cut_support (h : CutRowData k μ G C)
    (ht : T ⊆ {i | SharedCutAnchor k μ G E p i a})
    (hn : T.Nonempty) (hs : T.Countable) :
    ∃ X ⊆ E, X.Countable ∧ T ⊆ StrictLimitPoints X ∧
      ∀ i ∈ T, ∀ n ≥ a, {l ∈ X | (l,n+1) ∈ G (horizontalRow k 0 i)}.Finite := by
  letI := hn.to_subtype
  letI : Countable T := hs.to_subtype
  let P (w : T × ℕ) (l : Point δ) := (l,a+w.2+1) ∉ G (horizontalRow k 0 w.1.val)
  have aux (j) (hj : j ∈ T) : Order.cof (Iio j) = ℵ₀ ∧
      ∃ K, CutLaw E j K ∧ ∀ t, K.Eventually (P t) := by
    have z : SharedCutAnchor k μ G E p j a := ht hj
    obtain ⟨K,hK,hc⟩ := z.cross h
    exact ⟨z.countable,K,hK,fun w => hc _ (ht w.1.property) _ (Nat.le_add_right a w.2)⟩
  obtain ⟨X,hX,hc,hlim,he⟩ := shared_cut_selection hn hs P aux
  refine ⟨X,hX,hc,hlim,fun i hi n hna => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hna
  exact (he (⟨i,hi⟩,m)).subset fun _ hl => ⟨hl.1,fun hno => hno hl.2⟩

end InfinitaryCombinatorics.PCF
