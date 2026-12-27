import Formalizations.CHBracket.Compress
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Numeral

/-!
# The three-colour obstruction, internally in ZF

An explicit finite ordinal suffices against a bound of two. No
well-foundedness of the ambient first-order model is needed.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

variable {M : Structure.{1}} (z : M.Models ZF)

private theorem third {α : Type*} {x y t : α} (h : x ≠ y) (i : x ≠ t) (j : y ≠ t)
    (p : α → Prop) (a : p x) (b : p y) (c : p t) (u v : α) :
    ∃ n, p n ∧ n ≠ u ∧ n ≠ v := by
  by_contra! two
  have d : ∀ n, p n → n = u ∨ n = v := fun n hn => or_iff_not_imp_left.mpr (two n hn)
  rcases d _ a with rfl|rfl <;> rcases d _ b with rfl|rfl <;>
    rcases d _ c with rfl|rfl <;> contradiction

include z in
theorem three {w : M.Domain} (hw : M.IsOmega w) :
    ∃ d, Internal.Num_d 3 d ∧ M.mem d w ∧ M.MemberSubset d w ∧ (∃ a, M.mem a d) ∧
      ∀ b c, ∃ t, M.mem t d ∧ t ≠ b ∧ t ≠ c := by
  obtain ⟨x,ex,hx⟩ := hw.1.1
  obtain ⟨y,hy,hy'⟩ := hw.1.2 _ hx
  obtain ⟨t,ht,ht'⟩ := hw.1.2 _ hy'
  obtain ⟨d,hd,hd'⟩ := hw.1.2 _ ht'
  have ne {a b} (h : M.mem a b) : a ≠ b := by
    rintro rfl
    exact KP.mem_irrefl_d (ZF.modelsKP z) _ h
  have xy := hy.predecessor_mem
  have xt := (ht _).mpr (.inl xy)
  have yt := ht.predecessor_mem
  have xd := (hd _).mpr (.inl xt)
  have yd := (hd _).mpr (.inl yt)
  have num : Internal.Num_d 3 d := by
    simp only [Internal.Num_d]
    exact ⟨t,⟨y,⟨x,ex,hy⟩,ht⟩,hd⟩
  exact ⟨d,num,hd',(hw.isOrdinal (ZF.modelsKP z)).transitive d hd',⟨x,xd⟩,
    third (ne xy) (ne xt) (ne yt) (fun m => M.mem m d) xd yd hd.predecessor_mem⟩

theorem finite_excludes {w k c : M.Domain} (hw : M.IsOmega w)
    (h : AllFinite_d (canonical z) w k c) : ¬ Rainbow_d (canonical z) w k c := by
  intro yes
  obtain ⟨d,_,hd,sub,⟨a,ha⟩,diff⟩ := three z hw
  obtain ⟨R,paint,hits⟩ := rainbow_retract z sub ha yes
  obtain ⟨A,hs,eq,b,hb,t,ht,covered⟩ := h _ hd ⟨a,ha⟩ _ paint
  obtain ⟨m,hm,mb,mt⟩ := diff b t
  obtain ⟨x,hx,y,hy,ne,e⟩ := hits _ hs eq m hm
  have uniq := (paint x (hs _ hx) y (hs _ hy)).2.2 m hm
  rcases covered x hx y hy ne with l|r
  · exact mb (uniq b hb e l)
  · exact mt (uniq t ht e r)

theorem finite_excludes_strong (h : FiniteTheorem_d (canonical z)) :
    ¬ Strong_d (canonical z) := by
  obtain ⟨w,k,c,hw,hk,hc,thin⟩ := h
  rintro ⟨u,l,d,hu,hl,hd,yes⟩
  obtain rfl := Structure.IsOmega.eq_l z.1 hw hu
  obtain rfl := first_unique _ z hk hl
  obtain rfl := next_unique _ z hc hd
  exact finite_excludes z hw thin yes

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
