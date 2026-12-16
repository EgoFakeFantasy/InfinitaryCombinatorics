import InfinitaryCombinatorics.PCF.DoubleRowChoices

/-!
# One actual two-level spine from the shared-cut lemma
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

structure SharedCutSpine (k : Point δ → Cardinal.{u}) (E H T X : Set (Point δ))
    (i : Point δ) (a : ℕ) (P : ℕ × ℕ → Point δ → Prop)
    (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (L : ℕ → Point δ → Cardinal.{u}) (b c : ℕ → Cardinal.{u}) (z : ℕ × ℕ → Prop) :
    Prop extends DoubleRowSource k T X i P e x q L b c z where
  owners : T ⊆ H
  pool : X ⊆ E
  countable : X.Countable
  high : ∀ j ∈ insert i T, ∀ U, CutLaw X j U → ∃ τ, FullRowsOn k U j a τ

theorem SharedCutFamily.spine (w : SharedCutFamily k E H a)
    (h : CutRowData k μ G C) (hc : ∀ j ∈ H, Order.cof (Iio j) = ℵ₀)
    (hi : i ∈ H ∩ StrictLimitPoints H) (P : ℕ × ℕ → Point δ → Prop) :
    ∃ T X e x q L b c z, SharedCutSpine k E H T X i a P e x q L b c z := by
  obtain ⟨W,hW⟩ := prefix_cut_exists hi.2
  have haux (j) (hj : j ∈ ({i} : Set (Point δ))) : Order.cof (Iio j) = ℵ₀ ∧
      ∃ K, CutLaw H j K ∧ ∀ _ : PUnit.{u+1}, K.Eventually fun _ => True := by
    rw [show j = i from hj]
    exact ⟨hc i hi.1,W,hW,fun _ => W.eventually_of_forall fun _ => trivial⟩
  obtain ⟨T,ht,htc,hlim,_⟩ := shared_cut_selection (singleton_nonempty i)
    (countable_singleton i) (fun (_ : PUnit.{u+1}) _ => True) haux
  have hi' := hlim (mem_singleton i)
  obtain ⟨X,hx,hxc,hacc,hhigh⟩ := w (insert i T) (insert_subset hi.1 ht)
    (insert_nonempty _ _) (htc.insert _)
  obtain ⟨e,x,q,L,b,c,z,p⟩ := double_row_choices h hi' (hc _ hi.1)
    (show T ⊆ StrictLimitPoints X from (subset_insert _ _).trans hacc)
    (fun j hj => hc _ (ht hj)) P
  exact ⟨T,X,e,x,q,L,b,c,z,p,ht,hx,hxc,hhigh⟩

end InfinitaryCombinatorics.PCF
