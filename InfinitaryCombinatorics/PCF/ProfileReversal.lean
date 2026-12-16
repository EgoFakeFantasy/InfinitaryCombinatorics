import InfinitaryCombinatorics.PCF.SplitRowReversal

/-!
# Prescribed cuts: either strictly low or aliased to an actual earlier late row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

/-- The alias uses the same inner law at every retained owner and the
original flattened law, not a selected extension of the latter. -/
structure EarlierRowAlias (k : Point δ → Cardinal.{u}) (K : Ideal (Point δ))
    (x : Point δ → ℕ → Point δ) (B : Point δ → ℕ → Cardinal.{u})
    (a n r d : ℕ) (c : ℕ → Cardinal.{u}) (i : Point δ)
    (A : Point δ → Cardinal.{u}) : Prop where
  shift : ∃ m, 0 < m ∧ m < n ∧ a+m ≤ r ∧
    (K.Eventually fun j => A j = B j (m+1) ∧ HasTrueCofinality
      (frame (fun l => finStep (k l) (a+m+1)) (innerCutLaw x j)) (length (A j))) ∧
    HasTrueCofinality (frame (fun l => finStep (k l) (a+m+1)) (K.fubini (innerCutLaw x)))
      (length (finStep (k i) (r+1)))
  reversal : OuterRowReversal k K d c A (finStep (k i) (r+1))

theorem OrderedCutSpine.low_or_alias (w : OrderedCutSpine k μ S i a R e x q B)
    (o : FirstGapLadder k μ T i t d e c)
    (h : CutRowData k μ G C) (hS : S ⊆ C)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (ho : EarlyFlatOmission k i (K.fubini (innerCutLaw x)) a R') (hr : R' ≤ r)
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (p : SplitCutReadings K (innerCutLaw x) s Y F α z g' (k i) (finStep (k i) (r+1))) :
    ((K.fubini (innerCutLaw x)).Eventually fun l => (g' l).cof < k l) ∨
      EarlierRowAlias k K x B a n r d c i (endpointCofs (sectionOrd z)) := by
  by_cases hn : (K.fubini (innerCutLaw x)).Eventually fun l => (g' l).cof < k l
  · exact Or.inl hn
  have hw := w.split hk.1 he
  obtain ⟨l,hl,ht,hf⟩ := w.earlier_read h.aleph hk hw hs p hn
  have hal : a < l := lt_of_not_ge (fun hla => ho r hr l hla hf)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hal.le
  have hm : 0 < m := by omega
  have hb := w.flat_bound h hS hk.1 he hf
  have hmr := (finStep_strictMono _).le_iff_le.mp hb
  have ha : K.Eventually fun j => endpointCofs (sectionOrd z) j = B j (m+1) ∧
      horizontalRow k 0 j < endpointCofs (sectionOrd z) j := by
    apply K.eventually_mono (K.eventually_and hw.large ht)
    intro j hj
    obtain ⟨u,b,hp⟩ := w.layers j hj.1
    have h' : HasTrueCofinality
        (frame (fun l => finStep (k l) (a+m+1)) (innerCutLaw x j))
        (length (B j (m+1))) := hp.actual (m+1)
    have eq := unique_tcf _ hj.2 h'
    exact ⟨eq,(hp.above_terminal hm).trans_eq eq.symm⟩
  refine Or.inr ⟨⟨m,hm,by omega,by omega,?_,hf⟩,
    o.reverse_all h.aleph hk.1 he (K.eventually_mono ha fun _ h => h.2)
      (finStep_lt_omegaStep _ _) (p.outer K hk.1 (fun _ h => h)).2⟩
  exact K.eventually_mono (K.eventually_and ha ht) fun _ h => ⟨h.1.1,h.2⟩

end InfinitaryCombinatorics.PCF
