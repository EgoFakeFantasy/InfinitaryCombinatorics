import InfinitaryCombinatorics.MAD.FinRamsey
import InfinitaryCombinatorics.Forcing.MadMathiasFilter
import InfinitaryCombinatorics.Forcing.MadMillerTrace

/-!
# One simultaneous ground guess for each Mathias–Prikry name

Chodounský–Guzmán–Hrušák, Theorem 19(2) ⇒ (1). Rather than merging
the decisions for finitely many stems, apply the positive selector
hypothesis on disjoint coordinate sets, one per old stem. On each set
of coordinates every condition with that stem admits arbitrarily late
extensions deciding a correct guess.
-/
namespace InfinitaryCombinatorics.Forcing.MadMathias

open Set SetIdeal EDDestruction

variable {A : Set (Set ℕ)}

/-- The possibly bad Boolean piece is tested, not merely global names
which are forced eventually different at the top. -/
def NoED (A : Set (Set ℕ)) : Prop :=
  ∀ v : ℕ → ℕ → Completion (Poset A univ), PartitionName v → allOld v = ⊥

/-- A stronger form: a single old real for each name agrees infinitely
often at Boolean value one. -/
def GroundGuess (A : Set (Set ℕ)) : Prop :=
  ∀ v : ℕ → ℕ → Completion (Poset A univ), PartitionName v →
    ∃ g : ℕ → ℕ, tailValue different (checkName _ g) v = ⊥

theorem GroundGuess.noED (h : GroundGuess A) : NoED A := by
  intro v hv
  obtain ⟨g,hg⟩ := h _ hv
  exact bot_unique ((iInf_le _ g).trans_eq hg)

theorem ground_guess_of_selection (proper : ¬ InIdeal A univ)
    (hs : (generatedIdeal A).FinSelective) : GroundGuess A := by
  classical
  intro v hv
  have hj : (generatedIdeal A).Admissible :=
    ⟨proper,fun i => inIdeal_of_finite _ (finite_singleton i)⟩
  obtain ⟨e,sur⟩ := exists_surjective_nat (Finset ℕ)
  choose t mt pt using fun i => hs (fun k => increments v (e i) (Nat.pair i k))
    (fun k => increments_positive proper hv _ _)
  have prep (i k) : ∃ q : Poset A univ, ∃ a, e i ⊆ q.stem ∧
      t i k = (q.stem : Set ℕ) \ (e i : Set ℕ) ∧ cone q ≤ v (Nat.pair i k) a := by
    obtain ⟨q,sub,eq,a,read⟩ := (mt i k).2
    exact ⟨q,a,sub,eq,read⟩
  choose q a sub eq read using prep
  let g (n : ℕ) := a (Nat.unpair n).1 (Nat.unpair n).2
  refine ⟨g,bot_unique (iSup_le fun m => ?_)⟩
  rw [le_bot_iff]
  by_contra hn
  obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 _ hn
  obtain ⟨i,he⟩ := sur p.stem
  obtain ⟨k,km,dis⟩ := (pt i).late hj (b := univ \ p.pool) p.small m
  have comp : Compatible (q i k) p := by
    apply compatible_increment
    · rw [← he]
      exact sub i k
    rw [← he,← eq]
    exact dis
  obtain ⟨r,rq,rp⟩ := comp
  let n := Nat.pair i k
  have l : m ≤ n := km.le.trans (Nat.right_le_pair i k)
  have hit : cone r ≤ v n (g n) := by
    simp only [g,n,Nat.unpair_pair]
    exact (cone_mono rq).trans (read i k)
  have bad : ¬ different n (g n) (g n) := fun h => h rfl
  have miss : cone r ≤ (checkName _ g n (g n) ⊓ v n (g n))ᶜ :=
    (cone_mono rp).trans (le.trans ((iInf_le _ n).trans ((iInf_le _ l).trans
      ((iInf_le _ (g n)).trans ((iInf_le _ (g n)).trans (iInf_le _ bad))))))
  have miss' : cone r ≤ (v n (g n))ᶜ := by
    refine le_trans miss (compl_le_compl ?_)
    exact le_inf (by simp [checkName]) le_rfl
  exact cone_pos _ (bot_unique ((le_inf hit miss').trans inf_compl_eq_bot.le))

end InfinitaryCombinatorics.Forcing.MadMathias
