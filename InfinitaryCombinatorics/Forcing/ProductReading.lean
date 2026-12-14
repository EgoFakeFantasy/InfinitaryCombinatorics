import InfinitaryCombinatorics.Forcing.ProductProjection
import InfinitaryCombinatorics.Forcing.Reading

/-! Read a product name by comparing second coordinates only on
a countable set of conditions. First coordinates are unrestricted. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {P Q : Type} [Preorder P] [Preorder Q] {E : ℕ → Type}

theorem CCC.read_partition (cc : CCC P) {v : ∀ n, E n → Completion P}
    (hv : PartitionName v) :
    ∃ U : Set P, U.Countable ∧ ∀ n a p, cone p ⊓ v n a ≠ ⊥ →
      ∃ r ∈ U, cone r ≤ v n a ∧ Compatible p r := by
  haveI (n : ℕ) : Countable {a : E n // v n a ≠ ⊥} := by
    have size : #{a | v n a ≠ ⊥} < ℵ₁ :=
      cc.completion.indexed (v := fun a : {a | v n a ≠ ⊥} => v n a.val) (fun a => a.property)
        (fun a b ne => hv.2 n a.val b.val (fun e => ne (Subtype.ext e)))
    exact mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp size)
  obtain ⟨U,c,read⟩ := cc.read_countable
    (fun t : Σ n, {a : E n // v n a ≠ ⊥} => v t.1 t.2.val)
  refine ⟨U,c,fun n a p h => ?_⟩
  have nz : v n a ≠ ⊥ := fun e => h ((congrArg (cone p ⊓ ·) e).trans (inf_bot_eq _))
  exact read ⟨n,a,nz⟩ p h

namespace Product

variable [Nonempty P] [Nonempty Q]

theorem project_second (q : Q) :
    project (fst P Q).embed ((snd P Q).embed (cone q)) = ⊤ := by
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  apply ((fst P Q).cone_embed (q := (p,q))).mp
  exact ((snd P Q).cone_embed.mpr le_rfl).trans (le_map_project _ _)

theorem project_meet (p : P) (q : Q) (b : Completion (P × Q)) :
    cone p ⊓ project (fst P Q).embed ((snd P Q).embed (cone q) ⊓ b) = ⊥ ↔
      cone (p,q) ⊓ b = ⊥ := by
  have e : (fst P Q).embed (cone p) ⊓ ((snd P Q).embed (cone q) ⊓ b) =
      cone (p,q) ⊓ b :=
    (inf_assoc _ _ _).symm.trans (congrArg (· ⊓ b) (rectangle p q))
  exact (project_inf_eq_bot (fst P Q).embed (a := cone p)
    (b := (snd P Q).embed (cone q) ⊓ b)).trans (iff_of_eq (congrArg (· = ⊥) e))

theorem project_mono_on_tests {t q : Q} {b : Completion (P × Q)}
    (test : ∀ p : P, cone (p,t) ⊓ b ≠ ⊥ → cone (p,q) ⊓ b ≠ ⊥) :
    project (fst P Q).embed ((snd P Q).embed (cone t) ⊓ b) ≤
      project (fst P Q).embed ((snd P Q).embed (cone q) ⊓ b) := by
  rw [← compl_compl (project (fst P Q).embed ((snd P Q).embed (cone q) ⊓ b))]
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  apply cone_dense.detect
  rintro _ ⟨p,rfl⟩ l
  have pos : cone (p,t) ⊓ b ≠ ⊥ := fun e => cone_pos p (bot_unique
    ((le_inf le_rfl (l.trans inf_le_left)).trans_eq ((project_meet _ _ _).mpr e)))
  exact test p pos ((project_meet _ _ _).mp
    (le_compl_iff_disjoint_right.mp (l.trans inf_le_right)).eq_bot)

/-- The representatives may depend on the countable set of tests and
need not form a dense subset of Q. -/
theorem relative_good_of_tests (cc : CCC (P × Q))
    (trace : ∀ U : Set Q, U.Countable → ∃ T : Set Q, T.Countable ∧
      ∀ q, ∃ t ∈ T, ∀ r ∈ U, Compatible t r → Compatible q r)
    {D : ℕ → Type} (R : ∀ n, D n → E n → Prop) :
    RelativeGood R ℵ₁ (fst P Q).embed := by
  apply (basis (P := P) (Q := Q) cone_dense).relative_good_of_approximations R
  intro v hv
  obtain ⟨U,c,read⟩ := cc.read_partition hv
  obtain ⟨T,ct,rep⟩ := trace _ (c.image Prod.snd)
  choose w hw l using fun t : T =>
    hv.below (e := (fst P Q).embed) ((snd P Q).embed (cone t.val))
  obtain ⟨t,ht,_⟩ := rep (Classical.arbitrary Q)
  haveI : Nonempty T := ⟨⟨t,ht⟩⟩
  refine ⟨range w,range_nonempty _,mk_range_le.trans_lt
    (lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr ct)),forall_mem_range.mpr hw,?_⟩
  rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
  obtain ⟨s,hs,test⟩ := rep q
  let i : T := ⟨s,hs⟩
  refine ⟨w i,mem_range_self i,fun n a => ?_⟩
  have bound := l i n a
  rw [project_second] at bound ⊢
  refine bound.trans (project_mono_on_tests fun p h => ?_)
  obtain ⟨r,hr,le,comp⟩ := read n a _ h
  obtain ⟨left,right⟩ := compatible_pair.mp comp
  have cmp : Compatible (p,q) r := compatible_pair.mpr
    ⟨left,test _ (mem_image_of_mem _ hr) right⟩
  exact fun e => cone_compat.mpr cmp (bot_unique ((inf_le_inf_left _ le).trans_eq e))

end Product


end InfinitaryCombinatorics.Forcing
