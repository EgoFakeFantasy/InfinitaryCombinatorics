import InfinitaryCombinatorics.Forcing.CohenSlalom
import InfinitaryCombinatorics.Forcing.TailFamilies

/-! Simultaneous calculation for tail systems with finite capacity.
A fresh digit can defeat one response. Finite lists of challenges can
be met when their length is within the coordinate capacity. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Cohen
variable {I : Type} {D E : ℕ → Type} {R : ∀ n, D n → E n → Prop}
  {h : ℕ → ℕ}

theorem few_tail [∀ n, Countable (E n)] (code : ∀ n, ℕ → D n)
    (miss : ∀ n b, ∃ a, ¬ R n (code n a) b)
    {w : ∀ n, E n → Algebra I} (hw : PartitionName w) :
    {i | tailValue R (mapName code (row i)) w ≠ ⊥}.Countable := by
  obtain ⟨U,c,t⟩ := off_support (fun a : Σ n, E n => w a.1 a.2)
  apply c.mono
  intro i hi
  by_contra out
  apply hi
  refine iSup_eq_bot.mpr (fun k => cone_dense.detect ?_)
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨n,_,kn,fresh⟩ := fresh_tail p i infinite_univ k
  obtain ⟨b,hb⟩ := hw.possible (cone_pos p) n
  obtain ⟨a,bad⟩ := miss n b
  obtain ⟨r,rp,rb,ra⟩ := t i out ⟨n,b⟩ p hb n fresh a
  have neg : cone r ≤ (mapName code (row i) n (code n a) ⊓ w n b)ᶜ :=
    (cone_mono rp).trans (l.trans ((iInf_le _ n).trans ((iInf_le _ kn).trans
      ((iInf_le _ (code n a)).trans ((iInf_le _ b).trans (iInf_le _ bad))))))
  exact cone_pos r (bot_unique ((le_inf (le_inf (ra.trans (le_mapName code (row i) n a)) rb) neg).trans inf_compl_eq_bot.le))

theorem tail_bounding [∀ n, Countable (E n)] (fit : Fits R h)
    (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n) (code : ∀ n, ℕ → D n)
    (miss : ∀ n b, ∃ a, ¬ R n (code n a) b)
    (big : ℵ₁ ≤ #I) :
    BoundingValue PartitionName PartitionName (tailValue (B := Algebra I) R) ℵ₁ :=
  tail_unbounded_family fit grow (fun i => mapName code (row i))
    (fun i => (row_name i).map code) (fun _ => few_tail code miss) big

theorem tail_dominating [∀ n, Countable (E n)] (fit : Fits R h)
    (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n) (code : ∀ n, ℕ → D n)
    (miss : ∀ n b, ∃ a, ¬ R n (code n a) b)
    (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    DominatingValue PartitionName PartitionName (tailValue (B := Algebra I) R) #I :=
  tail_dominating_of_family fit grow (fun i => mapName code (row i))
    (fun i => (row_name i).map code) (fun _ => few_tail code miss) big pow
    (count_sequences (size (aleph0_lt_aleph_one.le.trans big) pow) pow)

end Cohen

end InfinitaryCombinatorics.Forcing
