import InfinitaryCombinatorics.Forcing.CohenTight
import InfinitaryCombinatorics.MAD.EDTree
import InfinitaryCombinatorics.Forcing.EDAgreement

/-!
# Cohen preservation for strongly MAD families of functions

Raghavan, *Maximal almost disjoint families of functions*, Definition 26
and Corollary 37. For total function names, countably many distinct
possibility relations on a dense basis suffice. The witness is one old
function for the whole sequence and the original Boolean condition; no
choice of a ground witness separately below each stronger condition.
This is not the elementary-submodel condition of Definition 29.
-/

namespace InfinitaryCombinatorics.Forcing
open Invariants Set MADTheory

namespace EDNames
variable {F : Set (ℕ → ℕ)} {B : Type} [CompleteBooleanAlgebra B] {p : B}
  {v : ℕ → ℕ → B}

/-- The finite ground union to avoid. -/
noncomputable def mask (v : ℕ → ℕ → B) (H : Finset (ℕ → ℕ)) : ℕ → B :=
  ⨆ f ∈ H, fun n => v n (f n)

/-- Every finite union of old graphs is missed on infinitely many
coordinates. This is forced avoidance, not just its consistency with p. -/
def Positive (F : Set (ℕ → ℕ)) (p : B) (v : ℕ → ℕ → B) :=
  ∀ H : Finset (ℕ → ℕ), (∀ f ∈ H, f ∈ F) → p ≤ infiniteValue (fun n => (mask v H n)ᶜ)

theorem positive_of_ed (ed : ∀ f ∈ F, p ≤ tailValue different (checkName B f) v) :
    Positive F p v := by
  classical
  intro H sub
  have aux : p ≤ (infiniteValue (mask v H))ᶜ := by
    induction H using Finset.induction_on with
    | empty => simp [mask,infiniteValue]
    | @insert f H _ ih =>
      have eq : mask v (insert f H) = fun n => v n (f n) ⊔ mask v H n := by
        rw [mask, Finset.iSup_insert]
        rfl
      rw [eq, infiniteValue_union,compl_sup]
      refine le_inf ?_ (ih fun g hg => sub g (Finset.mem_insert_of_mem hg))
      have he := ed f (sub f (Finset.mem_insert_self _ _))
      rw [different_eq] at he
      exact he
  have full : infiniteValue (mask v H) ⊔ infiniteValue (fun n => (mask v H n)ᶜ) = ⊤ := by
    rw [← infiniteValue_union]
    refine top_unique (le_iInf fun k => le_iSup_of_le k (le_iSup_of_le le_rfl ?_))
    simp
  refine aux.trans ?_
  have le := congrArg (fun b : B => (infiniteValue (mask v H))ᶜ ⊓ b) full
  simp only [inf_sup_left,compl_inf_eq_bot,bot_sup_eq,inf_top_eq] at le
  exact inf_eq_left.mp le

/-- A compatible table entry at condition q. -/
def cells (v : ℕ → ℕ → B) (q : B) :=
  {z : ℕ × ℕ | q ⊓ v z.1 z.2 ≠ ⊥}

theorem Positive.escapes (pos : Positive F p v) (hv : PartitionName v)
    {q : B} (nz : q ≠ ⊥) (l : q ≤ p)
    (H : Finset (ℕ → ℕ)) (sub : ∀ f ∈ H, f ∈ F) (N : ℕ) :
    ∃ n ≥ N, ∃ m, (n,m) ∈ cells v q ∧ ∀ f ∈ H, m ≠ f n := by
  obtain ⟨n,t⟩ := compatible_piece nz ((l.trans (pos H sub)).trans (iInf_le _ N))
  rw [inf_iSup_eq] at t
  obtain ⟨hn,u⟩ := positive_join t
  obtain ⟨m,w⟩ := hv.possible u n
  refine ⟨n,hn,m,fun bad => w (bot_unique
    ((inf_le_inf_right _ inf_le_left).trans_eq bad)),fun f hf eq => ?_⟩
  subst m
  have lt : v n (f n) ≤ mask v H n := by
    simp only [mask,iSup_apply]
    exact le_iSup_of_le f (le_iSup_of_le hf le_rfl)
  apply w
  exact bot_unique ((inf_le_inf inf_le_right lt).trans compl_inf_eq_bot.le)

/-- A nontriviality step: totality of the name and ground Van Douwen
maximality turn finite escape into infinitely many active old graphs.
One cannot infer this just from ideal positivity on the plane. -/
theorem Positive.active (pos : Positive F p v) (hv : PartitionName v)
    (vd : VanDouwen F) {q : B} (nz : q ≠ ⊥) (l : q ≤ p) :
    {g ∈ F | (cells v q ∩ graph g).Infinite}.Infinite :=
  (show EDTrees.TailEscapes F (cells v q) from pos.escapes hv nz l).active vd

/-- The order-dense basis only needs to generate countably many
different possibility tables per name. It need not be countable. -/
def CountableTables (P : Set B) :=
  ∀ v : ℕ → ℕ → B, (cells v '' P).Countable

variable {P : Set B}

/-- Countably many arbitrary (not necessarily functional) relation names
with possibly *different* local supports. All supports are preserved. -/
theorem CountableTables.hits (ct : CountableTables P) (d : DenseBasis P)
    (h : StronglyMADED F) {ι : Type} [Countable ι]
    (w : ι → ℕ → ℕ → B) (b : ι → B)
    (out : ∀ i q, q ∈ P → q ≤ b i → EDTrees.TailEscapes F (cells (w i) q)) :
    ∃ g ∈ F, ∀ i, b i ≤ agree (w i) g := by
  classical
  let T := ⋃ i, cells (w i) '' {q ∈ P | q ≤ b i}
  have cnt : T.Countable := countable_iUnion fun i => (ct (w i)).mono
    (image_mono fun _ h => h.1)
  have pos (s : T) : EDTrees.TailEscapes F s.val := by
    obtain ⟨i,q,⟨hq,lq⟩,e⟩ := mem_iUnion.mp s.property
    rw [← e]
    exact out i q hq lq
  letI : Countable T := cnt.to_subtype
  obtain ⟨g,hg,hit⟩ := h.relations Subtype.val pos
  refine ⟨g,hg,fun i => le_iInf fun k => ?_⟩
  refine (le_compl_iff_disjoint_right.mpr
    (disjoint_iff.mpr (d.detect ?_))).trans_eq (compl_compl _)
  intro q hq lo
  have m : cells (w i) q ∈ T := mem_iUnion.mpr ⟨i,q,⟨hq,lo.trans inf_le_left⟩,rfl⟩
  obtain ⟨n,kn,pt⟩ := hit ⟨_,m⟩ k
  have hi : w i n (g n) ≤ ⨆ t ≥ k, w i t (g t) :=
    le_iSup_of_le n (le_iSup_of_le kn le_rfl)
  exact pt (bot_unique ((inf_le_inf (lo.trans inf_le_right) hi).trans compl_inf_eq_bot.le))

theorem CountableTables.preserves_strong (ct : CountableTables P) (d : DenseBasis P)
    (h : StronglyMADED F) (w : ℕ → ℕ → ℕ → B) (hw : ∀ i, PartitionName (w i))
    (pos : ∀ i, Positive F p (w i)) :
    ∃ g ∈ F, ∀ i, p ≤ agree (w i) g :=
  ct.hits d h w (fun _ => p) (fun i _ hq l => (pos i).escapes (hw i) (d.1 _ hq) l)

theorem CountableTables.preserves_maximal (ct : CountableTables P) (d : DenseBasis P)
    (h : StronglyMADED F) (hv : PartitionName v) :
    (⨅ f : F, tailValue different (checkName B f.val) v) = ⊥ := by
  by_contra nz
  let p := ⨅ f : F, tailValue different (checkName B f.val) v
  have ed (f) (hf : f ∈ F) : p ≤ tailValue different (checkName B f) v :=
    iInf_le _ (⟨f,hf⟩ : F)
  obtain ⟨g,hg,hit⟩ := ct.preserves_strong d h (fun _ => v) (fun _ => hv)
    (fun _ => positive_of_ed ed)
  have e := ed g hg
  rw [different_eq] at e
  exact nz (bot_unique ((le_inf (hit 0) e).trans inf_compl_eq_bot.le))

/-- Includes the literal binary Cohen forcing Fn(ω,2), as well as
arbitrary countable preorders. -/
theorem countable_tables (Q : Type) [Preorder Q] [Countable Q] :
    CountableTables (range (cone (P := Q))) :=
  fun _ => (countable_range _).image _

end EDNames

namespace Cohen
open EDNames
variable {I : Type} {F : Set (ℕ → ℕ)}

theorem countable_tables :
    CountableTables (range (cone (P := Poset I))) := by
  intro v
  let u (n : ℕ) := v n.unpair.1 n.unpair.2
  let decode (s : Set ℕ) := {z : ℕ × ℕ | Nat.pair z.1 z.2 ∈ s}
  refine ((countable_possibilities u).image decode).mono ?_
  rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
  refine ⟨_,mem_range_self q,?_⟩
  ext ⟨n,m⟩
  simp [decode,possiblePoints,u,EDNames.cells]

theorem preserves_strong_ed (h : StronglyMADED F) (w : ℕ → ℕ → ℕ → Completion (Poset I))
    (hw : ∀ i, PartitionName (w i)) {p : Completion (Poset I)}
    (pos : ∀ i, Positive F p (w i)) :
    ∃ g ∈ F, ∀ i, p ≤ agree (w i) g :=
  countable_tables.preserves_strong cone_dense h w hw pos

theorem preserves_maximal_ed (h : StronglyMADED F) {v : ℕ → ℕ → Completion (Poset I)}
    (hv : PartitionName v) :
    (⨅ f : F, tailValue different (checkName _ f.val) v) = ⊥ :=
  countable_tables.preserves_maximal cone_dense h hv

end Cohen
end InfinitaryCombinatorics.Forcing
