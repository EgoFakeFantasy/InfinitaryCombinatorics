import Formalizations.MeetingMAD.GrammarCarrier
import Formalizations.MeetingMAD.SquareBorel

namespace Formalizations.MeetingMAD

open Set

theorem GrammarSmall.uniform {g : PrefixGrammar} {height : ℕ → ℕ} {A : Bank BoxTuple} :
    GrammarSmall g height A ↔ ∃ K, ∀ n k, K < k → ¬GrammarLevel g height n k (A n) := by
  constructor
  · rintro ⟨K,N,hN⟩
    let M := max K ((Finset.range N).sup height)
    refine ⟨M,fun n k hk h => ?_⟩
    by_cases hn : N ≤ n
    · exact hN n hn k (lt_of_le_of_lt (le_max_left _ _) hk) h
    · have hcap : height n ≤ M := (Finset.le_sup (f := height) (Finset.mem_range.mpr (lt_of_not_ge hn))).trans (le_max_right _ _)
      exact (not_lt_of_ge (h.1.trans hcap)) hk
  · rintro ⟨K,hK⟩
    exact ⟨K,0,fun n _ k hk => hK n k hk⟩

abbrev GrammarCode (D : Bank BoxTuple) := Tagged D → Bool

def decodeGrammarCode {D : Bank BoxTuple} (χ : GrammarCode D) : Set (Tagged D) := {p | χ p = true}

def grammarCapCode (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple) (K : ℕ) : Set (GrammarCode D) :=
  {χ | ∀ n k, K < k → ¬GrammarLevel g height n k (trace D (decodeGrammarCode χ) n)}

def BadGrammarWitness (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple) (K : ℕ) :=
  {W : Finset (Tagged D) // ∃ n k, K < k ∧ GrammarLevel g height n k (trace D (↑W : Set (Tagged D)) n)}

def grammarCylinder {D : Bank BoxTuple} (W : Finset (Tagged D)) : Set (GrammarCode D) :=
  ⋂ p ∈ W, {χ | χ p = true}

theorem grammarCylinder_isOpen {D : Bank BoxTuple} (W : Finset (Tagged D)) : IsOpen (grammarCylinder W) := by
  unfold grammarCylinder
  apply isOpen_biInter_finset
  intro p hp
  change IsOpen ((fun χ : GrammarCode D => χ p) ⁻¹' ({true} : Set Bool))
  exact (isOpen_discrete ({true} : Set Bool)).preimage (show Continuous (fun χ : GrammarCode D => χ p) from continuous_apply p)

theorem mem_grammarCylinder {D : Bank BoxTuple} {W : Finset (Tagged D)} {χ : GrammarCode D} :
    χ ∈ grammarCylinder W ↔ (↑W : Set (Tagged D)) ⊆ decodeGrammarCode χ := by
  simp [grammarCylinder,decodeGrammarCode,Set.subset_def]

theorem grammarCapCode_compl (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hD : ∀ n, (D n).Finite) (K : ℕ) :
    (grammarCapCode g height D K)ᶜ = ⋃ W : BadGrammarWitness g height D K, grammarCylinder W.val := by
  classical
  ext χ
  constructor
  · intro h
    change ¬∀ n k, K < k → ¬GrammarLevel g height n k (trace D (decodeGrammarCode χ) n) at h
    push Not at h
    obtain ⟨n,k,hk,hbad⟩ := h
    let B := {p : Tagged D | p.val.1 = n ∧ p ∈ decodeGrammarCode χ}
    have hB : B.Finite := (finite_tag_prefix hD (n+1)).subset
      (fun p hp => by change p.val.1 < n+1; rw [hp.1]; omega)
    let W := hB.toFinset
    have hW : (↑W : Set (Tagged D)) = B := hB.coe_toFinset
    have hEq : trace D (↑W : Set (Tagged D)) n = trace D (decodeGrammarCode χ) n := by
      rw [hW]
      ext a
      constructor
      · rintro ⟨hd,ha⟩
        exact ⟨hd,ha.2⟩
      · rintro ⟨hd,ha⟩
        exact ⟨hd,rfl,ha⟩
    refine Set.mem_iUnion.mpr ⟨⟨W,n,k,hk,by rw [hEq]; exact hbad⟩,?_⟩
    exact mem_grammarCylinder.mpr (by rw [hW]; exact fun _ h => h.2)
  · intro h
    obtain ⟨W,hW⟩ := Set.mem_iUnion.mp h
    obtain ⟨n,k,hk,hbad⟩ := W.property
    intro hcap
    have hsub := mem_grammarCylinder.mp hW
    exact hcap n k hk ⟨hbad.1,hbad.2.mono (trace_mono hsub n)⟩

theorem grammarCapCode_isClosed (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hD : ∀ n, (D n).Finite) (K : ℕ) : IsClosed (grammarCapCode g height D K) := by
  rw [← isOpen_compl_iff,grammarCapCode_compl g height D hD]
  exact isOpen_iUnion (fun W => grammarCylinder_isOpen W.val)

theorem grammarIdeal_Fsigma (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hD : ∀ n, (D n).Finite) (res : GrammarReserve g) :
    ∃ C : ℕ → Set (GrammarCode D), (∀ K, IsClosed (C K)) ∧
      {χ : GrammarCode D | (grammarIdeal g height D res).Small (fun p => χ p = true)} = ⋃ K, C K := by
  refine ⟨grammarCapCode g height D,grammarCapCode_isClosed g height D hD,?_⟩
  ext χ
  constructor
  · intro h
    change GrammarSmall g height (trace D (decodeGrammarCode χ)) at h
    obtain ⟨K,hK⟩ := GrammarSmall.uniform.mp h
    exact Set.mem_iUnion.mpr ⟨K,hK⟩
  · intro h
    obtain ⟨K,hK⟩ := Set.mem_iUnion.mp h
    exact GrammarSmall.uniform.mpr ⟨K,hK⟩

end Formalizations.MeetingMAD