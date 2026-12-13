import InfinitaryCombinatorics.Forcing.CohenSlalom
import InfinitaryCombinatorics.Forcing.TailValue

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
    BoundingValue PartitionName PartitionName (tailValue (B := Algebra I) R) ℵ₁ := by
  obtain ⟨S,size,escape⟩ := one_outside big
  refine ⟨⟨(fun i => mapName code (row i)) '' S,mk_image_le.trans size,?_,?_⟩,fun _ small => fit.small grow small⟩
  · rintro _ ⟨i,_,rfl⟩
    exact (row_name i).map code
  intro w hw
  obtain ⟨i,hi,out⟩ := escape _ (few_tail code miss hw)
  exact bot_unique ((iInf_le_of_le (mapName code (row i)) (iInf_le _ (mem_image_of_mem (fun j => mapName code (row j)) hi))).trans_eq
    (Classical.byContradiction out))

theorem tail_dominating [∀ n, Countable (E n)] (fit : Fits R h)
    (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n) (code : ∀ n, ℕ → D n)
    (miss : ∀ n b, ∃ a, ¬ R n (code n a) b)
    (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    DominatingValue PartitionName PartitionName (tailValue (B := Algebra I) R) #I := by
  haveI (n : ℕ) : Nonempty (E n) := (fit n ∅ (Nat.zero_le _)).nonempty
  choose f sur using fun n => exists_surjective_nat (E n)
  let enc (v : ∀ n, E n → Algebra I) (n m : ℕ) := v n (f n m)
  have inj : Function.Injective enc := by
    intro v w eq
    funext n a
    obtain ⟨m,rfl⟩ := sur n a
    exact congrFun (congrFun eq n) m
  have cnt := count_sequences (count_sequences
    (size (aleph0_lt_aleph_one.le.trans big) pow) pow) pow
  refine ⟨⟨{w | PartitionName w},(mk_set_le _).trans ((mk_le_of_injective inj).trans cnt),
    fun _ h => h,?_⟩,?_⟩
  · intro v hv
    obtain ⟨w,hw,test⟩ := fit.diagonal grow (fun _ => v) (fun _ => hv)
    exact top_unique (le_iSup_of_le w (le_iSup_of_le hw (test 0).ge))
  intro J small f hf
  obtain ⟨i,hi⟩ := outside big small _ (fun j => few_tail code miss (hf j))
  exact ⟨_,(row_name i).map code,fun j => Classical.byContradiction (hi j)⟩

end Cohen

end InfinitaryCombinatorics.Forcing
