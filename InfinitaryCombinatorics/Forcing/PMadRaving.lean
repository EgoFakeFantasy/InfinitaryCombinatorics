import InfinitaryCombinatorics.Forcing.PMadNames
import InfinitaryCombinatorics.MAD.RavingExtension

/-!
# The P-MAD generic family is raving

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Proposition 34;
Chodounský–Guzmán, *Indestructibility of ideals and MAD families*,
Proposition 74. Use all Boolean names for sequences of rows of
finite blocks, and all names for the small set tested or returned.
The proof gives the Boolean inequality on the full part where
the test holds, even if the test is not forced by the top.
-/

namespace InfinitaryCombinatorics.Forcing.PMad
open Set SetIdeal MADTheory

/-- Agreement of a subset name with a ground set. -/
noncomputable def agrees (x : ℕ → Algebra) (b : Set ℕ) : Algebra := by
  classical
  exact ⨅ n, if n ∈ b then x n else (x n)ᶜ

theorem ground_cover (x : ℕ → Algebra) : (⨆ b, agrees x b) = ⊤ := by
  classical
  refine top_unique (refine_le fun p _ => ?_)
  obtain ⟨q,qp,h⟩ := read x p
  refine ⟨q,qp,le_iSup_of_le {n | cone q ≤ x n} (le_iInf fun n => ?_)⟩
  split
  · exact ‹n ∈ {i | cone q ≤ x i}›
  · exact (h n).resolve_left ‹n ∉ {i | cone q ≤ x i}›

/-- By ground_cover all real names are mixtures of ground sets;
small_eq identifies the finite generators on each piece. -/
noncomputable def smallName (x : ℕ → Algebra) : Algebra :=
  ⨆ b, agrees x b ⊓ small b

theorem check_small (b : Set ℕ) : smallName (checkSubset Algebra b) = small b := by
  classical
  apply le_antisymm
  · apply iSup_le
    intro a
    by_cases h : a = b
    · subst a; exact inf_le_right
    obtain ⟨n,hn⟩ := not_forall.mp (mt Set.ext h)
    have e : agrees (checkSubset Algebra b) a ≤ ⊥ := by
      apply iInf_le_of_le n
      by_cases ha : n ∈ a <;> by_cases hb : n ∈ b <;>
        simp_all [checkSubset]
    exact inf_le_left.trans (e.trans bot_le)
  refine le_iSup_of_le b (le_inf (le_iInf fun n => ?_) le_rfl)
  by_cases hn : n ∈ b <;> simp [checkSubset,hn]

abbrev Table := ℕ → Finset ℕ → Algebra

/-- For every small b, eventually some block in the nth row avoids b. -/
noncomputable def gammaValue (X : Table) : Algebra :=
  ⨅ x : ℕ → Algebra, (smallName x)ᶜ ⊔
    ⨆ k : ℕ, ⨅ n ≥ k, ⨆ s : Finset ℕ, X n s ⊓ ⨅ i ∈ s, (x i)ᶜ

/-- Some one small b eventually contains a whole block from every row. -/
noncomputable def packedValue (X : Table) : Algebra :=
  ⨆ x : ℕ → Algebra, smallName x ⊓
    ⨆ k : ℕ, ⨅ n ≥ k, ⨆ s : Finset ℕ, X n s ⊓ ⨅ i ∈ s, x i

variable {p : Poset} {X : Table}

def rows (p : Poset) (X : Table) : ℕ → Set (Set ℕ) :=
  blockRows (fun n => {s | cone p ≤ X n s})

theorem test_at (hp : cone p ≤ gammaValue X)
    (dec : ∀ n s, cone p ≤ X n s ∨ cone p ≤ (X n s)ᶜ) :
    UniversalGamma (generatedIdeal p.fam) (rows p X) := by
  constructor
  · rintro n _ ⟨s,_,rfl⟩
    exact s.finite_toSet
  intro b hb
  have h := hp.trans (iInf_le _ (checkSubset Algebra b))
  rw [check_small] at h
  have g := le_inf (small_le (p := p) (b := b) hb) h
  rw [inf_sup_left,inf_compl_eq_bot,bot_sup_eq] at g
  obtain ⟨q,qp,k,hq⟩ := cone_le_iSup_iff.mp (g.trans inf_le_right) p le_rfl
  apply (finite_lt_nat k).subset
  intro n bad
  change n < k
  by_contra! hn
  obtain ⟨s,hit⟩ := compatible_piece (cone_pos q) (hq.trans (iInf₂_le n hn))
  have yes : cone p ⊓ X n s ≠ ⊥ :=
    fun e => hit (bot_unique ((inf_le_inf (cone_mono qp) inf_le_left).trans_eq e))
  apply bad
  refine ⟨_,⟨s,decided_yes (dec n s) yes,rfl⟩,disjoint_left.mpr ?_⟩
  intro i hsi hib
  apply hit
  apply bot_unique
  exact inf_le_right.trans (inf_le_right.trans
    ((iInf₂_le i (show i ∈ s from hsi)).trans (by simp [checkSubset,hib])))

theorem packed_at {q : Poset} (qp : q ≤ p) (h : Packed q.fam (rows p X)) :
    cone q ≤ packedValue X := by
  obtain ⟨b,hb,fin⟩ := packed_small h
  obtain ⟨k,hk⟩ := fin.bddAbove
  refine le_iSup_of_le (checkSubset Algebra b)
    (le_inf ((small_le hb).trans_eq (check_small b).symm)
      (le_iSup_of_le (k+1) (le_iInf fun n => le_iInf fun hn => ?_)))
  have good : ∃ s ∈ rows p X n, s ⊆ b :=
    by_contra fun bad => (Nat.not_succ_le_self _) (hn.trans (hk bad))
  obtain ⟨_,⟨s,hs,rfl⟩,sub⟩ := good
  refine le_iSup_of_le s (le_inf ((cone_mono qp).trans hs)
    (le_iInf fun i => le_iInf fun hi => ?_))
  simp [checkSubset,show i ∈ b from sub hi]

theorem raving (X : Table) : gammaValue X ≤ packedValue X := by
  refine refine_le fun p hp => ?_
  obtain ⟨q,qp,hq⟩ := read (fun i : ℕ × Finset ℕ => X i.1 i.2) p
  have test := test_at ((cone_mono qp).trans hp) (fun n s => hq (n,s))
  obtain ⟨b,sub,ho,hit⟩ := gamma_pack q.count q.ad.1.nonempty test
  rcases b.finite_or_infinite with fin | inf
  · exact ⟨q,qp,packed_at le_rfl ⟨b,sub,Or.inl fin,hit⟩⟩
  have ad := ad_insert_orthogonal q.ad.2 inf ho
  have rq := add_le q b ad
  exact ⟨_,rq.trans qp,packed_at rq ⟨b,sub,Or.inr (mem_insert _ _),hit⟩⟩

theorem generic_raving_mad :
    GenericMAD ∧ ∀ X : Table, gammaValue X ≤ packedValue X := ⟨generic_mad,raving⟩

end InfinitaryCombinatorics.Forcing.PMad
