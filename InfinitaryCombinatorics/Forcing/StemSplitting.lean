import InfinitaryCombinatorics.Forcing.StemLimit
import InfinitaryCombinatorics.Forcing.StemContinuum

/-! A later coordinate splits all earlier infinite names. Pick an
earlier point beyond the current stem, graft the decision without changing
the stem, then extend exactly to the point before choosing its parity. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] {R : ℕ → ℕ → Prop} (C : Presentation I R)

theorem exact_length (large : Stem.AllowsLarge R) (i : I) (p : C.Poset)
    {n : ℕ} (l : C.len i p ≤ n) : ∃ q ≤ p, C.len i q = n := by
  induction n,l using Nat.le_induction with
  | base => exact ⟨p,le_rfl,rfl⟩
  | succ n _ ih =>
    obtain ⟨r,rp,e⟩ := ih
    obtain ⟨m,hm⟩ := C.append large i r
    obtain ⟨q,qr,h,_⟩ := hm _ (Nat.lt_succ_self m)
    exact ⟨q,qr.trans rp,h.trans (congrArg Nat.succ e)⟩

noncomputable def color (i : I) (n : ℕ) := event (C.real i n) (fun a => a % 2 = 0)

theorem hits (large : Stem.AllowsLarge R) {i : I} {v : ℕ → C.Algebra}
    {w : ℕ → ℕ → C.Algebra} (hw : PartitionName w) (old : C.Earlier i w)
    (pick : ∀ k n, w k n ≤ ⨆ _ : k ≤ n, v n)
    (s : ℕ → C.Algebra) (room : ∀ n m, ∃ a > m, C.real i n a ≤ s n) :
    InfiniteName (fun n => v n ⊓ s n) := by
  obtain ⟨u,h⟩ := C.decode hw old
  intro k
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr fun r _ => ?_
  let l := max k (C.len i r)
  let y := cond (C.earlier i) (raw r)
  have full : cone y ≤ ⨆ n, u.val l n := le_top.trans (u.property.1 l).ge
  obtain ⟨z,zy,n,zn⟩ := cone_le_iSup_iff.mp full _ le_rfl
  obtain ⟨t,tr,tz,eq⟩ := C.graft C.final_eq i r z zy
  have tv : cone t ≤ w l n := by
    rw [← h]
    exact (C.projection i).cone_embed.mpr ((cone_mono tz).trans zn)
  have ln : l ≤ n := by
    by_contra bad
    exact cone_pos t (bot_unique ((tv.trans (pick _ _)).trans
      (iSup_le fun le => (bad le).elim)))
  have mem := (tv.trans (pick _ _)).trans (iSup_le fun _ => le_rfl)
  have len : C.len i t = C.len i r := congrArg (fun c : Cell I => c.1.1) eq
  obtain ⟨q,qt,e⟩ := C.exact_length large i t
    (len.le.trans ((le_max_right _ _).trans ln))
  obtain ⟨m,hm⟩ := C.append large i q
  obtain ⟨a,gt,ok⟩ := room n m
  obtain ⟨b,bq,_,hit⟩ := hm _ gt
  rw [e] at hit
  exact ⟨b,(bq.trans qt).trans tr,n,le_iSup_of_le ((le_max_left _ _).trans ln)
    (le_inf ((cone_mono (bq.trans qt)).trans mem) (hit.trans ok))⟩

theorem split (large : Stem.AllowsLarge R) {i : I} {v : ℕ → C.Algebra}
    {w : ℕ → ℕ → C.Algebra} (hw : PartitionName w) (old : C.Earlier i w)
    (pick : ∀ k n, w k n ≤ ⨆ _ : k ≤ n, v n) :
    splits v (C.color i) = ⊤ := by
  refine top_unique (le_inf (infiniteValue_iff.mpr
    (C.hits large hw old pick (C.color i) ?_)).ge (infiniteValue_iff.mpr
      (C.hits large hw old pick (fun n => (C.color i n)ᶜ) ?_)).ge)
  · intro n m
    exact ⟨2*m+2,Nat.lt_succ_of_le (Nat.le_succ_of_le (by rw [two_mul]; exact Nat.le_add_right _ _)),le_iSup_of_le (2*m+2) (le_iSup_of_le
      (show (2*m+2)%2 = 0 by omega) le_rfl)⟩
  intro n m
  refine ⟨2*m+1,Nat.lt_succ_of_le (by rw [two_mul]; exact Nat.le_add_right _ _),le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_)⟩
  by_contra pos
  have bad : (2*m+1)%2 = 0 := event_of_compatible (p := C.color i n) (i := n)
    (a := 2*m+1) (T := fun a => a%2 = 0)
    (C.partition large i) (by rw [inf_comm]; exact pos) le_rfl
  omega

theorem subset_count (big : ℵ₀ ≤ #I) (pow : #I ^ ℵ₀ = #I) : #(ℕ → C.Algebra) ≤ #I := by
  have b : #C.Poset + 1 ≤ #I :=
    (add_le_add (size C.finalOrder big) (one_le_aleph0.trans big)).trans_eq (add_eq_self big)
  exact count_sequences ((knaster C.final_eq).ccc.size.trans
    ((power_le_power_right b).trans_eq pow)) pow

variable [Nonempty I] [NoMaxOrder I]

theorem reaping (large : Stem.AllowsLarge R) (unc : ℵ₀ < Order.cof I)
    (reg : Order.cof I = #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue InfiniteName (fun _ => True) (splits (B := C.Algebra)) #I := by
  have cnt := C.subset_count (unc.trans_eq reg).le pow
  refine ⟨⟨{v | InfiniteName v},(mk_set_le _).trans cnt,fun _ h => h,?_⟩,?_⟩
  · intro s _
    obtain ⟨v,hv,h⟩ := unsplit_diagonal (fun _ => s)
    exact bot_unique ((iInf_le_of_le v (iInf_le _ hv)).trans_eq (h 0))
  intro J small v hv
  choose w pick total dis using fun j k =>
    refine_cover (fun n => ⨆ _ : k ≤ n, v j n) (hv j k)
  have ok (j) : PartitionName (w j) := ⟨total j,dis j⟩
  obtain ⟨i,h⟩ := C.read_family unc (small.trans_eq reg.symm) w ok
  exact ⟨C.color i,trivial,fun j => C.split large (ok j) (h j) (fun k n => pick j k n)⟩

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration
