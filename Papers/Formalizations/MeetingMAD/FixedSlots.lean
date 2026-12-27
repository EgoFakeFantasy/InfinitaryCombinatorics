import Formalizations.MeetingMAD.PrefixGrammar

namespace Formalizations.MeetingMAD

open Set

structure BoxSlot where
  arity : ℕ
  width : ℕ
  free : Bool

def slotArities (slots : List BoxSlot) : List ℕ := slots.map BoxSlot.arity
def slotWidths (slots : List BoxSlot) : List ℕ := slots.map BoxSlot.width

def freeArities : List BoxSlot → List ℕ
  | [] => []
  | s::ss => if s.free then s.arity :: freeArities ss else freeArities ss

def freeWidths : List BoxSlot → List ℕ
  | [] => []
  | s::ss => if s.free then s.width :: freeWidths ss else freeWidths ss

def freeParts : List BoxSlot → BoxTuple → BoxTuple
  | s::ss,X::Xs => if s.free then X :: freeParts ss Xs else freeParts ss Xs
  | _,_ => []

def fillFixed : List BoxSlot → BoxTuple → BoxTuple → BoxTuple
  | [],_,_ => []
  | s::ss,X::Xs,Z => if s.free then
      match Z with
      | Y::Ys => Y :: fillFixed ss Xs Ys
      | [] => []
    else X :: fillFixed ss Xs Z
  | _,_,_ => []

def SlotLaw (slots : List BoxSlot) : Prop :=
  ∀ s ∈ slots, 0 < s.arity ∧ s.arity ≤ s.width ∧ (s.free = false → s.width = s.arity)

def SlotsReady (N : ℕ) : List BoxSlot → BoxTuple → Prop
  | [],[] => True
  | s::ss,X::Xs => (if s.free then N ≤ X.card else X.card = s.arity) ∧ SlotsReady N ss Xs
  | _,_ => False

theorem free_arities_length (slots : List BoxSlot) :
    (freeArities slots).length = (freeWidths slots).length := by
  induction slots with
  | nil => rfl
  | cons s ss ih => cases h : s.free <;> simp [freeArities,freeWidths,h,ih]

theorem freeArity_pos {slots : List BoxSlot} (h : SlotLaw slots) :
    ∀ a ∈ freeArities slots, 0 < a := by
  induction slots with
  | nil => simp [freeArities]
  | cons s ss ih =>
    intro a ha
    have hs : SlotLaw ss := fun t ht => h t (by simp [ht])
    cases he : s.free with
    | false => exact ih hs a (by simpa [freeArities,he] using ha)
    | true =>
      simp only [freeArities,he,if_true,List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact (h s (by simp)).1
      · exact ih hs a ha

theorem SlotsReady.free_maps {N : ℕ} {slots : List BoxSlot} {pools : BoxTuple}
    (h : SlotsReady N slots pools) :
    ∃ fs, CoordMaps (freeArities slots) fs (Finset.range N) (freeParts slots pools) := by
  induction slots generalizing pools with
  | nil =>
    cases pools with
    | nil => exact ⟨[],trivial⟩
    | cons X pools => exact False.elim h
  | cons s ss ih =>
    cases pools with
    | nil => exact False.elim h
    | cons X pools =>
      obtain ⟨fs,hfs⟩ := ih h.2
      cases he : s.free with
      | false => exact ⟨fs,by simpa [freeArities,freeParts,he] using hfs⟩
      | true =>
        have hN : N ≤ X.card := by simpa [he] using h.1
        obtain ⟨f,hf⟩ := exists_range_embedding N X hN
        exact ⟨f::fs,by simp only [freeArities,freeParts,he,if_true,CoordMaps]; exact ⟨hf,hfs⟩⟩

theorem SlotsReady.free_parts_length {N : ℕ} {slots : List BoxSlot} {pools : BoxTuple}
    (h : SlotsReady N slots pools) : (freeParts slots pools).length = (freeArities slots).length := by
  induction slots generalizing pools with
  | nil => cases pools <;> simp [freeParts,freeArities]
  | cons s ss ih =>
    cases pools with
    | nil => exact False.elim h
    | cons X pools => cases he : s.free <;> simp [freeParts,freeArities,he,ih h.2]

theorem SlotsReady.fill_member {N : ℕ} {slots : List BoxSlot} {pools t : BoxTuple}
    (h : SlotsReady N slots pools)
    (ht : BoxMember (freeArities slots) (freeParts slots pools) t) :
    BoxMember (slotArities slots) pools (fillFixed slots pools t) := by
  induction slots generalizing pools t with
  | nil => cases pools <;> simp [SlotsReady,BoxMember,fillFixed,slotArities,PartsSizes,PartsSubset] at *
  | cons s ss ih =>
    cases pools with
    | nil => exact False.elim h
    | cons X pools =>
      cases he : s.free with
      | false =>
        have hX : X.card = s.arity := by simpa [he] using h.1
        have ht' : BoxMember (freeArities ss) (freeParts ss pools) t := by
          simpa [freeArities,freeParts,he] using ht
        have hrec := ih h.2 ht'
        have heq : fillFixed (s::ss) (X::pools) t = X::fillFixed ss pools t := by
          simp [fillFixed,he]
        rw [heq]
        exact ⟨⟨hX,hrec.1⟩,⟨Finset.Subset.refl _,hrec.2⟩⟩
      | true =>
        cases t with
        | nil =>
          simp [BoxMember,freeArities,he,PartsSizes] at ht
        | cons Y t =>
          have ht' : Y.card = s.arity ∧ PartsSizes (freeArities ss) t ∧
              Y ⊆ X ∧ PartsSubset t (freeParts ss pools) := by
            simpa only [BoxMember,freeArities,freeParts,he,if_true,PartsSizes,PartsSubset,and_assoc]
              using ht
          have hrec := ih h.2 ⟨ht'.2.1,ht'.2.2.2⟩
          exact (show BoxMember (slotArities (s::ss)) (X::pools)
            (Y::fillFixed ss pools t) from ⟨⟨ht'.1,hrec.1⟩,⟨ht'.2.2.1,hrec.2⟩⟩) |>
              fun hR => by simpa [fillFixed,he] using hR

theorem SlotsReady.fill_pools {N : ℕ} {slots : List BoxSlot} {pools Q : BoxTuple}
    (h : SlotsReady N slots pools) (law : SlotLaw slots)
    (hQ : PartsSizes (freeWidths slots) Q) (hsub : PartsSubset Q (freeParts slots pools)) :
    PartsSizes (slotWidths slots) (fillFixed slots pools Q) ∧
      PartsSubset (fillFixed slots pools Q) pools := by
  induction slots generalizing pools Q with
  | nil =>
    cases pools <;> simp [SlotsReady,fillFixed,slotWidths,PartsSizes,PartsSubset] at *
  | cons s ss ih =>
    cases pools with
    | nil => exact False.elim h
    | cons X pools =>
      have law' : SlotLaw ss := fun t ht => law t (by simp [ht])
      cases he : s.free with
      | false =>
        have hX : X.card = s.width :=
          (show X.card = s.arity by simpa [he] using h.1).trans ((law s (by simp)).2.2 he).symm
        have hQ' : PartsSizes (freeWidths ss) Q := by simpa [freeWidths,he] using hQ
        have hs' : PartsSubset Q (freeParts ss pools) := by simpa [freeParts,he] using hsub
        have hrec := ih h.2 law' hQ' hs'
        exact (show PartsSizes (slotWidths (s::ss)) (X::fillFixed ss pools Q) ∧
          PartsSubset (X::fillFixed ss pools Q) (X::pools) from
          ⟨⟨hX,hrec.1⟩,⟨Finset.Subset.refl _,hrec.2⟩⟩) |> fun hR => by simpa [fillFixed,he] using hR
      | true =>
        cases Q with
        | nil => simp [freeWidths,he,PartsSizes] at hQ
        | cons Y Q =>
          have hQ' : Y.card = s.width ∧ PartsSizes (freeWidths ss) Q := by
            simpa [freeWidths,he,PartsSizes] using hQ
          have hs' : Y ⊆ X ∧ PartsSubset Q (freeParts ss pools) := by
            simpa [freeParts,he,PartsSubset] using hsub
          have hrec := ih h.2 law' hQ'.2 hs'.2
          exact (show PartsSizes (slotWidths (s::ss)) (Y::fillFixed ss pools Q) ∧
            PartsSubset (Y::fillFixed ss pools Q) (X::pools) from
            ⟨⟨hQ'.1,hrec.1⟩,⟨hs'.1,hrec.2⟩⟩) |> fun hR => by simpa [fillFixed,he] using hR

/-- Any tuple in a filled subbox has the original fixed coordinates,
and hence is the filling of a genuine tuple of the free factors. -/
theorem SlotsReady.unfill {N : ℕ} {slots : List BoxSlot} {pools Q t : BoxTuple}
    (h : SlotsReady N slots pools) (hQ : PartsSizes (freeWidths slots) Q)
    (ht : BoxMember (slotArities slots) (fillFixed slots pools Q) t) :
    ∃ u, BoxMember (freeArities slots) Q u ∧ fillFixed slots pools u = t := by
  induction slots generalizing pools Q t with
  | nil =>
    cases pools with
    | nil =>
      cases Q with
      | nil =>
        cases t with
        | nil => exact ⟨[],⟨trivial,trivial⟩,rfl⟩
        | cons X t => exact False.elim ht.1
      | cons X Q => exact False.elim hQ
    | cons X pools => exact False.elim h
  | cons s ss ih =>
    cases pools with
    | nil => exact False.elim h
    | cons X pools =>
      cases t with
      | nil => exact False.elim ht.1
      | cons Y t =>
        cases he : s.free with
        | false =>
          have hX : X.card = s.arity := by simpa [he] using h.1
          have hfill : fillFixed (s::ss) (X::pools) Q = X::fillFixed ss pools Q := by simp [fillFixed,he]
          rw [hfill] at ht
          have ht' : Y.card = s.arity ∧ PartsSizes (slotArities ss) t ∧
              Y ⊆ X ∧ PartsSubset t (fillFixed ss pools Q) :=
            ⟨ht.1.1,ht.1.2,ht.2.1,ht.2.2⟩
          have heq : Y = X := Finset.eq_of_subset_of_card_le ht'.2.2.1 (by rw [hX,ht'.1])
          have hQ' : PartsSizes (freeWidths ss) Q := by simpa [freeWidths,he] using hQ
          obtain ⟨u,hu,hum⟩ := ih h.2 hQ' ⟨ht'.2.1,ht'.2.2.2⟩
          exact ⟨u,by simpa [freeArities,he] using hu,by simp [fillFixed,he,hum,heq]⟩
        | true =>
          cases Q with
          | nil => simp [freeWidths,he,PartsSizes] at hQ
          | cons Z Q =>
            have ht' : Y.card = s.arity ∧ PartsSizes (slotArities ss) t ∧
                Y ⊆ Z ∧ PartsSubset t (fillFixed ss pools Q) := by
              simpa only [BoxMember,slotArities,List.map_cons,fillFixed,he,if_true,PartsSizes,PartsSubset,and_assoc] using ht
            have hQ'' : PartsSizes (freeWidths ss) Q := by
              simp [freeWidths,he,PartsSizes] at hQ
              exact hQ.2
            obtain ⟨u,hu,hum⟩ := ih h.2 hQ'' ⟨ht'.2.1,ht'.2.2.2⟩
            refine ⟨Y::u,?_,by simp [fillFixed,he,hum]⟩
            simpa only [BoxMember,freeArities,he,ite_true,PartsSizes,PartsSubset] using
              (show (Y.card = s.arity ∧ PartsSizes (freeArities ss) u) ∧
                Y ⊆ Z ∧ PartsSubset u Q from ⟨⟨ht'.1,hu.1⟩,⟨ht'.2.2.1,hu.2⟩⟩)
theorem freeWidth_le {slots : List BoxSlot} {K : ℕ}
    (h : ∀ s ∈ slots, s.width ≤ K) : ∀ w ∈ freeWidths slots, w ≤ K := by
  induction slots with
  | nil => simp [freeWidths]
  | cons s ss ih =>
    intro w hw
    have h' : ∀ s ∈ ss, s.width ≤ K := fun s hs => h s (by simp [hs])
    cases he : s.free with
    | false => exact ih h' w (by simpa [freeWidths,he] using hw)
    | true =>
      simp only [freeWidths,he,if_true,List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact h s (by simp)
      · exact ih h' w hw

theorem freeArity_le {slots : List BoxSlot} {K : ℕ}
    (h : ∀ s ∈ slots, s.arity ≤ K) : ∀ a ∈ freeArities slots, a ≤ K := by
  induction slots with
  | nil => simp [freeArities]
  | cons s ss ih =>
    intro a ha
    have h' : ∀ s ∈ ss, s.arity ≤ K := fun s hs => h s (by simp [hs])
    cases he : s.free with
    | false => exact ih h' a (by simpa [freeArities,he] using ha)
    | true =>
      simp only [freeArities,he,if_true,List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact h s (by simp)
      · exact ih h' a ha

theorem Fits.of_uniform {ks : List ℕ} {K : ℕ} {Q : BoxTuple}
    (hQ : PartsSizes (List.replicate ks.length K) Q)
    (hks : ∀ a ∈ ks, a ≤ K) : Fits ks Q := by
  induction ks generalizing Q with
  | nil => cases Q <;> simp [PartsSizes,Fits] at *
  | cons a ks ih =>
    cases Q with
    | nil => exact False.elim hQ
    | cons X Q =>
      have hQ' : X.card = K ∧ PartsSizes (List.replicate ks.length K) Q := hQ
      exact ⟨by rw [hQ'.1]; exact hks a (by simp),ih hQ'.2 (fun a ha => hks a (by simp [ha]))⟩

theorem SignatureLE.uniform {ks : List ℕ} {K : ℕ}
    (h : ∀ a ∈ ks, a ≤ K) : SignatureLE ks (List.replicate ks.length K) := by
  induction ks with
  | nil => trivial
  | cons a ks ih => exact ⟨h a (by simp),ih (fun b hb => h b (by simp [hb]))⟩

/-- Finite product Ramsey with some coordinates frozen at their unique
full tuple. Widths of the genuinely free factors alone must grow. -/
theorem finite_box_ramsey_fixed {γ : Type*} [Finite γ] [Nonempty γ]
    (slots : List BoxSlot) (law : SlotLaw slots) :
    ∃ N, ∀ pools, SlotsReady N slots pools → ∀ col : BoxTuple → γ,
      ∃ Q, PartsSizes (slotWidths slots) Q ∧ PartsSubset Q pools ∧
        ∃ a, ∀ t, BoxMember (slotArities slots) Q t → col t = a := by
  classical
  have hexK : ∃ K : ℕ, ∀ s ∈ slots, s.width ≤ K := by
    induction slots with
    | nil => exact ⟨0,by simp⟩
    | cons s ss ih =>
      obtain ⟨K,hK⟩ := ih (fun t ht => law t (by simp [ht]))
      refine ⟨max s.width K,fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_max_left _ _
      · exact (hK t ht).trans (le_max_right _ _)
  obtain ⟨K,hK⟩ := hexK
  let ar := freeArities slots
  let ws := freeWidths slots
  obtain ⟨N,hN⟩ := finite_ramsey_nat (γ := γ) ar.sum (ar.length*K)
  refine ⟨N,?_⟩
  intro pools hready col
  obtain ⟨fs,hfs⟩ := hready.free_maps
  let g := groupedMap ar fs
  obtain ⟨X,hXN,hXc,a,ha⟩ := hN (fun e => col (fillFixed slots pools (g e)))
  obtain ⟨P,hP,hbox⟩ := groupedMap_box ar fs X hfs.length_eq K (by omega)
  have harK : ∀ a ∈ ar, a ≤ K :=
    freeArity_le (fun s hs => (law s hs).2.1.trans (hK s hs))
  have hPsub : PartsSubset P (freeParts slots pools) := by
    apply complete_pools_subset_general (freeArity_pos law) (Fits.of_uniform hP harK)
      hready.free_parts_length
    intro t ht
    obtain ⟨e,he,rfl⟩ := hbox t ht
    exact (groupedMap_member hfs ⟨he.1.trans hXN,he.2⟩).2
  have hlen : ws.length = (List.replicate ar.length K).length := by
    simpa [ws,ar] using (free_arities_length slots).symm
  have hle : SignatureLE ws (List.replicate ar.length K) := by
    have heLen : ws.length = ar.length := by simpa using hlen
    rw [← heLen]
    exact SignatureLE.uniform (freeWidth_le hK)
  obtain ⟨P',hP',hP'sub⟩ := choose_subpools_general hlen hle hP
  have hQ := hready.fill_pools law hP' (hP'sub.trans hPsub)
  refine ⟨fillFixed slots pools P',hQ.1,hQ.2,a,?_⟩
  intro t ht
  obtain ⟨u,hu,heq⟩ := hready.unfill hP' ht
  obtain ⟨e,he,hge⟩ := hbox u ⟨hu.1,hu.2.trans hP'sub⟩
  rw [← heq,← hge]
  exact ha e he.1 he.2

end Formalizations.MeetingMAD