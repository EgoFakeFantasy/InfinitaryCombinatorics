import InfinitaryCombinatorics.Forcing.PartitionMADWeak
import InfinitaryCombinatorics.Forcing.MadMillerCohen
import InfinitaryCombinatorics.Forcing.ProductProjection

/-!
# A full countable tree of tests on one cone

The first fusion treats a whole level, the second treats all levels.
Each node is a positive ground set below the same final condition.
-/

namespace InfinitaryCombinatorics.Forcing.PartitionMAD
open Set

variable {p : Condition} {X : Set ℕ}

theorem bad_level (hp : p.family.Infinite) (F : List ℕ → Set ℕ) (hf : ∀ s, Pos small p (F s)) :
    ∃ q ≤ p, ∃ G : List ℕ → Set ℕ, (∀ s, Pos small q (G s)) ∧
      ∀ s, BadRows q (F s) (fun i => G (i :: s)) := by
  obtain ⟨e,onto⟩ := exists_surjective_nat (List ℕ)
  let V := {r : Condition // r ≤ p}
  have step (n : ℕ) (r : V) : ∃ t : V, ∃ Y, t.val ≤ r.val ∧ BadRows t.val (F (e n)) Y := by
    obtain ⟨t,tr,Y,h⟩ := bad_rows (hp.mono r.property.1) ((hf _).mono r.property)
    exact ⟨⟨t,tr.trans r.property⟩,Y,tr,h⟩
  choose t Y down rows using step
  let v (n : ℕ) := Nat.rec (motive := fun _ => V) ⟨p,le_rfl⟩ t n
  have ant : Antitone (fun n => (v n).val) := antitone_nat_of_succ_le fun n => down n (v n)
  obtain ⟨q,hq⟩ := countablyClosed _ ant
  have all (s : List ℕ) : ∃ y, BadRows q (F s) y := by
    obtain ⟨n,rfl⟩ := onto s
    exact ⟨_,(rows n (v n)).below (hq (n+1))⟩
  choose y hy using all
  let G : List ℕ → Set ℕ
    | [] => F []
    | i :: s => y s i
  refine ⟨q,hq 0,G,?_,fun s => hy s⟩
  rintro (_ | ⟨i,s⟩)
  · exact (hf _).mono (hq 0)
  exact (hy s).pos i

theorem bad_tree (hp : p.family.Infinite) (hx : Pos small p X) :
    ∃ q ≤ p, ∃ T : List ℕ → Set ℕ, T [] = X ∧ ∀ s, BadRows q (T s) (fun i => T (i :: s)) := by
  let V := {z : Condition × (List ℕ → Set ℕ) // z.1 ≤ p ∧ ∀ s, Pos small z.1 (z.2 s)}
  have step (v : V) : ∃ w : V, w.val.1 ≤ v.val.1 ∧
      ∀ s, BadRows w.val.1 (v.val.2 s) (fun i => w.val.2 (i :: s)) := by
    obtain ⟨t,l,G,good,bad⟩ := bad_level (hp.mono v.property.1.1) _ v.property.2
    exact ⟨⟨(t,G),l.trans v.property.1,good⟩,l,bad⟩
  choose f down rows using step
  let v (n : ℕ) : V := Nat.rec ⟨(p,fun _ => X),le_rfl,fun _ => hx⟩ (fun _ u => f u) n
  have ant : Antitone (fun n => (v n).val.1) := antitone_nat_of_succ_le fun n => down (v n)
  obtain ⟨q,hq⟩ := countablyClosed _ ant
  exact ⟨q,hq 0,fun s => (v s.length).val.2 s,rfl,fun s =>
    (rows (v s.length) s).below (hq (s.length+1))⟩

end InfinitaryCombinatorics.Forcing.PartitionMAD

/-!
# Transfer to the ordinary one-real Cohen order

Using the actual row tests of BGHR Proposition 82, label a node in
its positive set above its length. At a split almost all immediate
successors have finite intersection with any possibly small set.
Consequently no separated skeleton can be marked cofinally in that set.
This lets us reuse the library's sparse-label Cohen transfer directly,
without assuming the existence of a tight restriction.
-/

namespace InfinitaryCombinatorics.Forcing.PartitionMAD
open Set MADTheory
variable {p : Condition} {X : Set ℕ} {T : List ℕ → Set ℕ} {k : List ℕ → ℕ}

theorem rows_mono (rows : ∀ s, BadRows p (T s) (fun i => T (i :: s))) {s t : List ℕ}
    (st : s <:+ t) : T t ⊆ T s := by
  obtain ⟨u,rfl⟩ := st
  induction u with
  | nil => exact Subset.rfl
  | cons i u ih => exact ((rows (u ++ s)).sub i).trans ih

theorem sparse_of_rows (rows : ∀ s, BadRows p (T s) (fun i => T (i :: s)))
    (labels : ∀ s, k s ∈ T s) (grow : ∀ s, s.length ≤ k s) {b : Set ℕ}
    (ok : cone p ⊓ small b ≠ ⊥) : MadMiller.Sparse k b := by
  intro g sep marked
  obtain ⟨d,hd,suf⟩ := sep []
  obtain ⟨m,hm⟩ := ((rows (g [])).trace b ok).bddAbove
  obtain ⟨_,⟨i,rfl⟩,lt⟩ := (infinite_range_of_injective hd).exists_gt m
  let v := d i :: g []
  have fin : (b ∩ T v).Finite := not_infinite.mp (fun e => lt.not_ge (hm e))
  obtain ⟨r,hr⟩ := fin.bddAbove
  let u := List.replicate (r + v.length) 0 ++ [i]
  obtain ⟨s,sg,us,hit⟩ := marked u
  have vg : v <:+ g u := (suf i).trans (sep.mono ⟨_,rfl⟩)
  have both : r < s.length ∧ v.length < s.length := by
    simp only [u,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at us
    omega
  rcases List.suffix_or_suffix_of_suffix vg sg with vs | sv
  · exact both.1.not_ge ((grow _).trans (hr ⟨hit,rows_mono rows vs (labels _)⟩))
  exact both.2.not_ge sv.length_le

/-- One old Cohen name suffices on the entire strengthened cone,
including against the future generators of the generic ideal. -/
theorem cohen_name (hp : p.family.Infinite) (hx : Pos small p X) :
    ∃ q ≤ p, ∃ v : ℕ → Completion (Cohen.Poset ℕ),
      InfiniteName v ∧ ∀ b, cone q ⊓ small b ≠ ⊥ → finiteOn v b = ⊤ := by
  obtain ⟨q,qp,T,t,rows⟩ := bad_tree hp hx
  have h := valid_small hp
  have inf : ∀ s, (T s).Infinite := by
    rintro (_ | ⟨i,s⟩)
    · rw [t]; exact h.infinite le_rfl hx
    exact h.infinite qp ((rows s).pos i)
  choose k labels grow using fun s => (inf s).exists_gt s.length
  have l (s) := (grow s).le
  exact ⟨q,qp,MadMiller.transfer k,MadMiller.transfer_infinite l,
    fun _ hb => MadMiller.transfer_finite (sparse_of_rows rows labels l hb)⟩

end InfinitaryCombinatorics.Forcing.PartitionMAD

/-!
# Cohen destruction in the actual product

The second factor is the fixed countable Cohen order. The first
factor can add new families of reals, so the antecedent is the
first-coordinate Boolean truth of membership in the generic ideal,
not a ground enumeration of the family. We express the existential
by a join over genuine subset names in the product completion.
-/

namespace InfinitaryCombinatorics.Forcing.PartitionMAD
open Set

abbrev CohenExtension := Completion (Condition × Cohen.Poset ℕ)

noncomputable def inExtension : CompleteLatticeHom Algebra CohenExtension :=
  (Product.fst Condition (Cohen.Poset ℕ)).embed

/-- Every dense local witness lifts on the second coordinate. -/
theorem lift_cohen {q : Condition} {v : ℕ → Completion (Cohen.Poset ℕ)} (hi : InfiniteName v)
    (fin : ∀ b, cone q ⊓ small b ≠ ⊥ → finiteOn v b = ⊤) :
    ∃ w : ℕ → CohenExtension, infiniteValue w = ⊤ ∧
      ∀ b, inExtension (cone q ⊓ small b) ≤ finiteOn w b := by
  letI : Nonempty Condition := ⟨q⟩
  let e := (Product.snd Condition (Cohen.Poset ℕ)).embed
  refine ⟨e ∘ v,infiniteValue_iff.mpr (fun n => ?_),fun b => ?_⟩
  · simpa only [Function.comp_apply,map_iSup,map_top] using congrArg e (hi n)
  by_cases h : cone q ⊓ small b = ⊥
  · simp [h]
  have k : finiteOn (e ∘ v) b = ⊤ := by
    simpa only [finiteOn,Function.comp_apply,map_iSup,map_iInf,map_compl',map_top]
      using congrArg e (fin b h)
  exact le_top.trans k.ge

private theorem transfer_cone {B D : Type} [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra D] (e : CompleteLatticeHom B D) (u v : B) (z : D)
    (h : e (u ⊓ v) ≤ z) : e u ≤ (e v)ᶜ ⊔ z := by
  rw [map_inf] at h
  calc
    _ = e u ⊓ ((e v)ᶜ ⊔ e v) := by rw [compl_sup_eq_top,inf_top_eq]
    _ ≤ _ := by rw [inf_sup_left]; exact sup_le_sup inf_le_right h

/-- BGHR Proposition 82. The join also covers conditions at which
different local Cohen names are needed on different first-step pieces. -/
theorem cohen_destruction {p : Condition} (hp : p.family.Infinite) :
    inExtension (cone p) ≤
      ⨆ w : ℕ → CohenExtension, infiniteValue w ⊓
        ⨅ b, (inExtension (small b))ᶜ ⊔ finiteOn w b := by
  let Good := {q : Condition // ∃ v : ℕ → Completion (Cohen.Poset ℕ),
    InfiniteName v ∧ ∀ b, cone q ⊓ small b ≠ ⊥ → finiteOn v b = ⊤}
  have d : cone p ≤ ⨆ q : Good, cone q.val := by
    refine cone_le_iSup_iff.mpr fun r rp => ?_
    obtain ⟨q,qr,ok⟩ := cohen_name (hp.mono rp.1) ((valid_small hp).proper.mono rp)
    exact ⟨q,qr,⟨q,ok⟩,le_rfl⟩
  refine ((OrderHomClass.mono inExtension d).trans_eq (map_iSup _ _)).trans
    (iSup_le fun q => ?_)
  obtain ⟨v,hi,fin⟩ := q.property
  obtain ⟨w,wi,wf⟩ := lift_cohen hi fin
  refine le_iSup_of_le w (le_inf (le_top.trans wi.ge) (le_iInf fun b => ?_))
  exact transfer_cone inExtension (cone q.val) (small b) _ (wf b)

end InfinitaryCombinatorics.Forcing.PartitionMAD
