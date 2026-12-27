import Formalizations.MeetingMAD.SquareGeometry

namespace Formalizations.MeetingMAD

open Set

/-- The exact prefix capacity of a complete s-edge pool: a smaller r-prefix
can be extended precisely on the first r+(|V|-s) vertices. -/
theorem prefixPossible_iff {V t : Finset ℕ} {r s : ℕ}
    (hrs : r ≤ s) (hsV : s ≤ V.card) (ht : t.card = r) :
    (∃ e ⊆ V, e.card = s ∧ InitialPart t e) ↔
      t ⊆ takePart V (r + (V.card-s)) := by
  classical
  let U := takePart V (r + (V.card-s))
  have hcU : r + (V.card-s) ≤ V.card := by omega
  have hUs : InitialPart U V ∧ U.card = r + (V.card-s) := takePart_spec V _ hcU
  constructor
  · rintro ⟨e,heV,hec,hte⟩
    change t ⊆ U
    by_contra hn
    obtain ⟨x,hxt,hxU⟩ := Finset.not_subset.mp hn
    have hxV := heV (hte.1 hxt)
    have hsub : U ∩ e ⊆ t.erase x := by
      intro y hy
      obtain ⟨hyU,hye⟩ := Finset.mem_inter.mp hy
      have hyx := hUs.1.2 y hyU x (Finset.mem_sdiff.mpr ⟨hxV,hxU⟩)
      have hyt : y ∈ t := by
        by_contra hn
        exact (not_lt_of_ge hyx.le) (hte.2 x hxt y (Finset.mem_sdiff.mpr ⟨hye,hn⟩))
      exact Finset.mem_erase.mpr ⟨ne_of_lt hyx,hyt⟩
    have hi := Finset.card_le_card hsub
    have hdiff : U \ e ⊆ V \ e := Finset.sdiff_subset_sdiff hUs.1.1 (Finset.Subset.refl _)
    have hd := Finset.card_le_card hdiff
    have hsum := Finset.card_inter_add_card_sdiff U e
    have hVc := Finset.card_sdiff_add_card_eq_card heV
    have htc := Finset.card_erase_add_one hxt
    omega
  · intro htU
    change t ⊆ U at htU
    let B := V \ U
    have hsep : Separated t B := fun x hx y hy => hUs.1.2 x (htU hx) y hy
    have hB : B.card = s-r := by
      have hc := Finset.card_sdiff_add_card_eq_card hUs.1.1
      change (V \ U).card = s-r
      omega
    obtain ⟨e,hte,he,hec⟩ := extend_initial_part hsep s (by omega) (by omega)
    exact ⟨e,he.trans (Finset.union_subset (htU.trans hUs.1.1) Finset.sdiff_subset),hec,hte⟩

/-- Read an arbitrary deterministic finite signature of initial parts. -/
noncomputable def readPrefix : List ℕ → BoxTuple → BoxTuple
  | k::ks, X::Xs => takePart X k :: readPrefix ks Xs
  | _, _ => []

theorem readPrefix_eq_of_match {ks : List ℕ} {t u : BoxTuple}
    (hsize : PartsSizes ks t) (h : PrefixMatch t u) :
    readPrefix ks u = t := by
  induction ks generalizing t u with
  | nil => cases t <;> cases u <;> simp [PartsSizes,readPrefix] at *
  | cons k ks ih =>
    cases t with
    | nil => exact False.elim hsize
    | cons X t =>
      cases u with
      | nil => exact False.elim h
      | cons Y u =>
        have he : takePart Y k = X := by rw [← hsize.1]; exact takePart_eq h.1
        simp only [readPrefix,he,List.cons.injEq,true_and]
        exact ih hsize.2 h.2

/-- Componentwise prefix inequalities between finite signatures. -/
def SignatureLE : List ℕ → List ℕ → Prop
  | [], _ => True
  | r::rs,s::ss => r ≤ s ∧ SignatureLE rs ss
  | _, [] => False

def Fits : List ℕ → BoxTuple → Prop
  | [], [] => True
  | r::rs,X::Xs => r ≤ X.card ∧ Fits rs Xs
  | _, _ => False

theorem Fits.exists_tuple {ks : List ℕ} {pools : BoxTuple} (h : Fits ks pools) :
    ∃ t, BoxMember ks pools t := by
  induction ks generalizing pools with
  | nil =>
    cases pools with
    | nil => exact ⟨[],trivial,trivial⟩
    | cons X pools => exact False.elim h
  | cons k ks ih =>
    cases pools with
    | nil => exact False.elim h
    | cons X pools =>
      obtain ⟨Y,hY,hYc⟩ := Finset.exists_subset_card_eq h.1
      obtain ⟨t,ht⟩ := ih h.2
      exact ⟨Y::t,⟨hYc,ht.1⟩,⟨hY,ht.2⟩⟩

noncomputable def projectedPools : List ℕ → List ℕ → BoxTuple → BoxTuple
  | r::rs,s::ss,X::Xs => takePart X (r+(X.card-s)) :: projectedPools rs ss Xs
  | _,_,_ => []

/-- Exact finite product projection law: no estimate or asymptotic
substitution for the actual initial-part fibers is used. -/
theorem prefixBox_projection {lo hi : List ℕ} {pools t : BoxTuple}
    (hle : SignatureLE lo hi) (hfit : Fits hi pools) (ht : PartsSizes lo t) :
    PartsSubset t (projectedPools lo hi pools) ↔
      ∃ u, BoxMember hi pools u ∧ PrefixMatch t u := by
  induction lo generalizing hi pools t with
  | nil =>
    cases t with
    | nil =>
      constructor
      · intro _
        obtain ⟨u,hu⟩ := hfit.exists_tuple
        exact ⟨u,hu,trivial⟩
      · intro _
        exact trivial
    | cons X t => exact False.elim ht
  | cons r lo ih =>
    cases hi with
    | nil => exact False.elim hle
    | cons s hi =>
      cases pools with
      | nil => exact False.elim hfit
      | cons X pools =>
        cases t with
        | nil => exact False.elim ht
        | cons T t =>
          constructor
          · intro hsub
            obtain ⟨U,hUX,hUc,hInit⟩ :=
              (prefixPossible_iff hle.1 hfit.1 ht.1).2 hsub.1
            obtain ⟨u,hu,hm⟩ := (ih hle.2 hfit.2 ht.2).1 hsub.2
            exact ⟨U::u,⟨⟨hUc,hu.1⟩,⟨hUX,hu.2⟩⟩,⟨hInit,hm⟩⟩
          · rintro ⟨u,hu,hm⟩
            cases u with
            | nil => exact False.elim hu.1
            | cons U u =>
              exact ⟨(prefixPossible_iff hle.1 hfit.1 ht.1).1
                ⟨U,hu.2.1,hu.1.1,hm.1⟩,
                (ih hle.2 hfit.2 ht.2).2 ⟨u,⟨hu.1.2,hu.2.2⟩,hm.2⟩⟩

end Formalizations.MeetingMAD