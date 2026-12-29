import Formalizations.KatetovMaximalMADSplitting.NormalForms

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set
open MADTheory

variable {P : Submonoid MapClass} {M : MapSystem P} (D : ExtensionData P M)

/-- Right cancellation remains valid between old maps when the common suffix
is any new increasing map, since their equality on infinitely many points is
already enough in the old comparison monoid. -/
theorem old_cancel_new_suffix (D : ExtensionData P M) (p q : P) (h : MapClass)
    (he : p.val*h = q.val*h) : p = q := by
  have hh : TailEq (p.val.repr ∘ h.repr) (q.val.repr ∘ h.repr) := by
    apply TailEq.trans (MapClass.mul_repr p.val h).symm
    rw [he]
    exact MapClass.mul_repr q.val h
  apply M.agree_inf_eq
  rw [D.compatible p,D.compatible q]
  exact ((infinite_univ.sdiff (show {n | (p.val.repr ∘ h.repr) n ≠
    (q.val.repr ∘ h.repr) n}.Finite from hh)).image h.strictMono_repr.injective.injOn).mono
    (by rintro _ ⟨n,hn,rfl⟩; simpa using hn.2)

theorem ExtensionData.active_compare {w u : P} (hw : D.active w) (hu : D.active u) :
    (∃ t : P, u = w*t) ∨ (∃ t : P, w = u*t) := by
  have h := (hw.inter hu).infinite (infinite_range_of_injective D.g.strictMono_repr.injective)
  rcases M.compare w u h with h'|h'
  · exact Or.inr h'
  · exact Or.inl h'

/-- Indices of a block right divisor. A left factor in the old monoid can only
shorten the denominator by a common right divisor. -/
theorem Block.divisor_indices {b a : Block D} {t : P} (he : b.map = t.val*a.map) :
    ∃ z : P, a.denominator = b.denominator*z ∧
      t*a.numerator = b.numerator*z := by
  rcases D.active_compare b.active a.active with ⟨z,hz⟩|⟨z,hz⟩
  · have hh : D.h b.denominator b.active = z.val * D.h a.denominator a.active := by
      apply MapClass.left_cancel b.denominator.val
      have h₁ := D.factor b.denominator b.active
      have h₂ := D.factor a.denominator a.active
      have he' : a.denominator.val = b.denominator.val*z.val := congrArg Subtype.val hz
      rw [h₁,← mul_assoc,← he',h₂]
    refine ⟨z,hz,?_⟩
    apply old_cancel_new_suffix D _ _ (D.h a.denominator a.active)
    change (t.val*a.numerator.val)*D.h a.denominator a.active =
      (b.numerator.val*z.val)*D.h a.denominator a.active
    change b.numerator.val * D.h b.denominator b.active =
      t.val * (a.numerator.val * D.h a.denominator a.active) at he
    rw [hh,← mul_assoc,← mul_assoc] at he
    exact he.symm
  · have hh : D.h a.denominator a.active = z.val * D.h b.denominator b.active := by
      apply MapClass.left_cancel a.denominator.val
      have h₁ := D.factor a.denominator a.active
      have h₂ := D.factor b.denominator b.active
      have he' : b.denominator.val = a.denominator.val*z.val := congrArg Subtype.val hz
      rw [h₁,← mul_assoc,← he',h₂]
    have hnum : b.numerator = (t*a.numerator)*z := by
      apply old_cancel_new_suffix D _ _ (D.h b.denominator b.active)
      change b.numerator.val * D.h b.denominator b.active =
        ((t.val*a.numerator.val)*z.val)*D.h b.denominator b.active
      change b.numerator.val * D.h b.denominator b.active =
        t.val * (a.numerator.val * D.h a.denominator a.active) at he
      rw [hh] at he
      simpa only [mul_assoc] using he
    have hz1 := reduced_no_common_factor M b.reduced ⟨t*a.numerator,hnum⟩ ⟨a.denominator,hz⟩
    subst z
    simp only [mul_one] at hz hnum
    exact ⟨1,by simpa using hz.symm,by simpa using hnum.symm⟩

/-- Two blocks have a greatest common block right divisor. The common suffix
is constructed with the longer of the two comparable denominators. -/
theorem Block.greatest_common (b c : Block D) :
    ∃ d : Block D,
      (∃ x : P, b.map = x.val*d.map) ∧
      (∃ y : P, c.map = y.val*d.map) ∧
      ∀ a : Block D, (∃ x : P, b.map = x.val*a.map) →
        (∃ y : P, c.map = y.val*a.map) → ∃ z : P, d.map = z.val*a.map := by
  suffices main : ∀ b c : Block D, (∃ v : P, c.denominator = b.denominator*v) →
      ∃ d : Block D,
        (∃ x : P, b.map = x.val*d.map) ∧
        (∃ y : P, c.map = y.val*d.map) ∧
        ∀ a : Block D, (∃ x : P, b.map = x.val*a.map) →
          (∃ y : P, c.map = y.val*a.map) → ∃ z : P, d.map = z.val*a.map by
    rcases D.active_compare b.active c.active with h|h
    · exact main b c h
    · obtain ⟨d,hc,hb,hd⟩ := main c b h
      exact ⟨d,hb,hc,fun a h₁ h₂ => hd a h₂ h₁⟩
  intro b c hc
  obtain ⟨v,hv⟩ := hc
  have hh : D.h b.denominator b.active = v.val * D.h c.denominator c.active := by
    apply MapClass.left_cancel b.denominator.val
    have he : c.denominator.val = b.denominator.val*v.val := congrArg Subtype.val hv
    rw [D.factor,← mul_assoc,← he,D.factor]
  let d₀ := M.gcd (b.numerator*v) c.numerator
  obtain ⟨d,hd⟩ := D.reduce d₀ c.denominator c.active
  obtain ⟨x,y,hx,hy⟩ := M.gcd_divides (b.numerator*v) c.numerator
  have hx' : (b.numerator.val*v.val) = x.val*d₀.val := congrArg Subtype.val hx
  have hy' : c.numerator.val = y.val*d₀.val := congrArg Subtype.val hy
  refine ⟨d,⟨x,?_⟩,⟨y,?_⟩,?_⟩
  · change b.numerator.val * D.h b.denominator b.active = x.val*d.map
    rw [hh,← mul_assoc,hx',mul_assoc,hd]
  · change c.numerator.val * D.h c.denominator c.active = y.val*d.map
    rw [hy',mul_assoc,hd]
  · intro a hba hca
    obtain ⟨r,hr⟩ := hba
    obtain ⟨s,hs⟩ := hca
    obtain ⟨v',hv',hr'⟩ := Block.divisor_indices D hr
    obtain ⟨z,hz,hs'⟩ := Block.divisor_indices D hs
    have he : b.denominator*v' = b.denominator*(v*z) := by
      calc
        b.denominator*v' = a.denominator := hv'.symm
        _ = c.denominator*z := hz
        _ = b.denominator*(v*z) := by rw [hv,mul_assoc]
    have hz' : v' = v*z := M.left_cancel _ _ _ he
    rw [hz',← mul_assoc] at hr'
    have hgcd := M.gcd_mul_right (b.numerator*v) c.numerator z
    obtain ⟨t,ht⟩ := M.gcd_greatest ((b.numerator*v)*z) (c.numerator*z)
      a.numerator ⟨r,hr'.symm⟩ ⟨s,hs'.symm⟩
    have ht' : d₀.val*z.val = t.val*a.numerator.val := by
      rw [hgcd] at ht
      exact congrArg Subtype.val ht
    have hha : D.h c.denominator c.active = z.val * D.h a.denominator a.active := by
      apply MapClass.left_cancel c.denominator.val
      have he' : a.denominator.val = c.denominator.val*z.val := congrArg Subtype.val hz
      rw [D.factor,← mul_assoc,← he',D.factor]
    refine ⟨t,?_⟩
    rw [← hd,hha,← mul_assoc,ht',mul_assoc]
    rfl


def IsRightGCD (a b d : NormalForm D) : Prop :=
  RightDivides D d a ∧ RightDivides D d b ∧
    ∀ e, RightDivides D e a → RightDivides D e b → RightDivides D e d

theorem rightDivides_tail_one {a d : NormalForm D} (ha : a.2 = 1)
    (hd : RightDivides D d a) : d.2 = 1 := by
  rcases d with ⟨l,p⟩
  cases l with
  | nil =>
    obtain ⟨x,hx⟩ := (rightDivides_old_iff D p a).mp hd
    exact M.right_factor_one (ha.symm.trans hx)
  | cons b bs =>
    obtain ⟨l,t,c,hc,he⟩ := (rightDivides_nonempty_iff D b bs p a).mp hd
    exact (congrArg Prod.snd he).symm.trans ha

theorem rightGCD_old_of_empty (p : P) (a : NormalForm D) :
    IsRightGCD D (formOld D p) a (formOld D (M.gcd p a.2)) := by
  obtain ⟨x,y,hx,hy⟩ := M.gcd_divides p a.2
  refine ⟨(rightDivides_old_iff D _ _).mpr ⟨x,hx⟩,
    (rightDivides_old_iff D _ _).mpr ⟨y,hy⟩,?_⟩
  intro d hp ha
  obtain ⟨q,rfl⟩ := rightDivides_old_only D hp
  exact (rightDivides_old_iff D _ _).mpr
    (M.gcd_greatest p a.2 q ((rightDivides_old_iff D _ _).mp hp)
      ((rightDivides_old_iff D _ _).mp ha))

theorem rightGCD_distinct_tails (a b : NormalForm D) (hn : a.2 ≠ b.2) :
    IsRightGCD D a b (formOld D (M.gcd a.2 b.2)) := by
  obtain ⟨x,y,hx,hy⟩ := M.gcd_divides a.2 b.2
  refine ⟨(rightDivides_old_iff D _ _).mpr ⟨x,hx⟩,
    (rightDivides_old_iff D _ _).mpr ⟨y,hy⟩,?_⟩
  intro d ha hb
  rcases d with ⟨l,t⟩
  cases l with
  | nil =>
    exact (rightDivides_old_iff D _ _).mpr
      (M.gcd_greatest a.2 b.2 t ((rightDivides_old_iff D _ _).mp ha)
        ((rightDivides_old_iff D _ _).mp hb))
  | cons c cs =>
    obtain ⟨l,r,c',hc,he⟩ := (rightDivides_nonempty_iff D c cs t a).mp ha
    obtain ⟨l',r',c'',hc',he'⟩ := (rightDivides_nonempty_iff D c cs t b).mp hb
    exact False.elim (hn ((congrArg Prod.snd he).trans (congrArg Prod.snd he').symm))

theorem IsRightGCD.symm {a b d : NormalForm D} (h : IsRightGCD D a b d) :
    IsRightGCD D b a d := ⟨h.2.1,h.1,fun e he he' => h.2.2 e he' he⟩

private theorem last_eq_of_append (l m : List (Block D)) {a b : Block D}
    (h : l ++ [a] = m ++ [b]) : a = b := by
  have h' := congrArg List.reverse h
  simpa using (List.cons.inj (by simpa [List.reverse_append] using h' :
    a :: l.reverse = b :: m.reverse)).1

/-- If last blocks differ, every nonold common right divisor consists of a
single block with the same terminal old map. -/
theorem rightGCD_distinct_last (l m : List (Block D)) (b c : Block D) (p : P)
    (hn : b ≠ c) : ∃ d : NormalForm D, IsRightGCD D (l++[b],p) (m++[c],p) d := by
  obtain ⟨d,⟨x,hx⟩,⟨y,hy⟩,hg⟩ := Block.greatest_common D b c
  refine ⟨([d],p),?_⟩
  refine ⟨(rightDivides_nonempty_iff D d [] p _).mpr ⟨l,x,b,hx,rfl⟩,
    (rightDivides_nonempty_iff D d [] p _).mpr ⟨m,y,c,hy,rfl⟩,?_⟩
  intro e he he'
  rcases e with ⟨ls,q⟩
  cases ls with
  | nil =>
    exact (rightDivides_old_iff D q _).mpr ((rightDivides_old_iff D q (l++[b],p)).mp he)
  | cons a as =>
    obtain ⟨s,t,a',ha,heq⟩ := (rightDivides_nonempty_iff D a as q _).mp he
    obtain ⟨s',t',a'',ha',heq'⟩ := (rightDivides_nonempty_iff D a as q _).mp he'
    have hq : p = q := congrArg Prod.snd heq
    subst q
    cases as using List.reverseRecOn with
    | nil =>
      have h₁ : b = a' := last_eq_of_append D l s (congrArg Prod.fst heq)
      have h₂ : c = a'' := last_eq_of_append D m s' (congrArg Prod.fst heq')
      obtain ⟨z,hz⟩ := hg a ⟨t,by simpa [← h₁] using ha⟩ ⟨t',by simpa [← h₂] using ha'⟩
      exact (rightDivides_nonempty_iff D a [] p _).mpr ⟨[],z,d,hz,rfl⟩
    | append_singleton as e =>
      have h₁ : b = e := last_eq_of_append D l (s++a'::as)
        (by simpa [List.append_assoc] using congrArg Prod.fst heq)
      have h₂ : c = e := last_eq_of_append D m (s'++a''::as)
        (by simpa [List.append_assoc] using congrArg Prod.fst heq')
      exact False.elim (hn (h₁.trans h₂.symm))

theorem append_form_map (l : List (Block D)) (b : Block D) (p : P) :
    NormalForm.map D (l++[b],p) =
      NormalForm.map D (l,1) * NormalForm.map D ([b],p) := by
  simp [NormalForm.map,List.prod_append,mul_assoc]

theorem append_form_preserves_divisibility {l m : List (Block D)} (b : Block D) (p : P)
    (h : RightDivides D (l,1) (m,1)) :
    RightDivides D (l++[b],p) (m++[b],p) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  rw [append_form_map D m b p,append_form_map D l b p,ha,mul_assoc]

/-- Removing a common final block reduces the greatest-divisor question to
the two shorter block words, both having terminal identity. -/
theorem rightGCD_same_last (l m : List (Block D)) (b : Block D) (p : P)
    {d : NormalForm D} (hd : IsRightGCD D (l,1) (m,1) d) :
    IsRightGCD D (l++[b],p) (m++[b],p) (d.1++[b],p) := by
  have htail : d.2 = 1 := rightDivides_tail_one D rfl hd.1
  have hde : d = (d.1,1) := Prod.ext rfl htail
  refine ⟨append_form_preserves_divisibility D b p (by simpa only [← hde] using hd.1),
    append_form_preserves_divisibility D b p (by simpa only [← hde] using hd.2.1),?_⟩
  intro e he he'
  rcases e with ⟨ls,q⟩
  cases ls with
  | nil =>
    exact (rightDivides_old_iff D q _).mpr ((rightDivides_old_iff D q (l++[b],p)).mp he)
  | cons a as =>
    obtain ⟨s,t,a',ha,heq⟩ := (rightDivides_nonempty_iff D a as q _).mp he
    obtain ⟨s',t',a'',ha',heq'⟩ := (rightDivides_nonempty_iff D a as q _).mp he'
    have hq : p = q := congrArg Prod.snd heq
    subst q
    cases as using List.reverseRecOn with
    | nil =>
      have h₁ : b = a' := last_eq_of_append D l s (congrArg Prod.fst heq)
      exact (rightDivides_nonempty_iff D a [] p _).mpr ⟨d.1,t,b,h₁ ▸ ha,rfl⟩
    | append_singleton as c =>
      have h₁ : b = c := last_eq_of_append D l (s++a'::as)
        (by simpa [List.append_assoc] using congrArg Prod.fst heq)
      subst c
      have hl : l = s++a'::as := List.append_cancel_right
        (by simpa [List.append_assoc] using congrArg Prod.fst heq)
      have hm : m = s'++a''::as := List.append_cancel_right
        (by simpa [List.append_assoc] using congrArg Prod.fst heq')
      have hshort : RightDivides D (a::as,1) (l,1) :=
        (rightDivides_nonempty_iff D a as 1 _).mpr ⟨s,t,a',ha,by rw [hl]⟩
      have hshort' : RightDivides D (a::as,1) (m,1) :=
        (rightDivides_nonempty_iff D a as 1 _).mpr ⟨s',t',a'',ha',by rw [hm]⟩
      have hh : RightDivides D (a::as,1) (d.1,1) := hde ▸ hd.2.2 _ hshort hshort'
      exact append_form_preserves_divisibility D b p hh

theorem rightGCD_exists (a b : NormalForm D) : ∃ d : NormalForm D, IsRightGCD D a b d := by
  rcases a with ⟨l,p⟩
  rcases b with ⟨m,q⟩
  induction l using List.reverseRecOn generalizing m p q with
  | nil => exact ⟨_,rightGCD_old_of_empty D p (m,q)⟩
  | append_singleton l b ih =>
    by_cases ht : p = q
    · subst q
      cases m using List.reverseRecOn with
      | nil => exact ⟨_,IsRightGCD.symm D (rightGCD_old_of_empty D p (l++[b],p))⟩
      | append_singleton m c =>
        by_cases hbc : b = c
        · subst c
          obtain ⟨d,hd⟩ := ih 1 m 1
          exact ⟨_,rightGCD_same_last D l m b p hd⟩
        · exact rightGCD_distinct_last D l m b c p hbc
    · exact ⟨_,rightGCD_distinct_tails D _ _ ht⟩


theorem MapClass.eq_one_of_mul_eq_self (p q : MapClass) (he : p*q = q) : p = 1 := by
  by_contra hn
  obtain ⟨N,hN⟩ := MapClass.noFixed hn
  have hh := MapClass.mul_repr p q
  rw [he] at hh
  obtain ⟨K,hK⟩ := hh.bddAbove
  obtain ⟨n,hnm,hng⟩ := infinite_exists_gt (infinite_univ : (univ : Set ℕ).Infinite) (max N K)
  have hge : ∀ n, n ≤ q.repr n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have hlt : q.repr n < q.repr (n+1) := q.strictMono_repr (Nat.lt_succ_self n)
      change n+1 ≤ q.repr (n+1)
      omega
  have hn' : N ≤ q.repr n := (by omega : N ≤ n).trans (hge n)
  have hneq : n ∈ {i | q.repr i ≠ (p.repr ∘ q.repr) i} := Nat.ne_of_lt (hN _ hn')
  have hab := hK hneq
  omega

theorem rightDivides_antisymm {a b : NormalForm D}
    (ha : RightDivides D a b) (hb : RightDivides D b a) : a = b := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  have he : (NormalForm.map D y * NormalForm.map D x) * NormalForm.map D a =
      NormalForm.map D a := by
    rw [mul_assoc,← hx,← hy]
  have h := MapClass.mul_eq_one_left (MapClass.eq_one_of_mul_eq_self _ _ he)
  apply normalForm_injective D
  simpa only [h,one_mul] using hy

theorem rightGCD_unique {a b d d' : NormalForm D}
    (h : IsRightGCD D a b d) (h' : IsRightGCD D a b d') : d = d' :=
  rightDivides_antisymm D (h'.2.2 d h.1 h.2.1) (h.2.2 d' h'.1 h'.2.1)

noncomputable def extendedForm (a : extendedMonoid D) : NormalForm D :=
  a.property.choose

theorem extendedForm_spec (a : extendedMonoid D) :
    NormalForm.map D (extendedForm D a) = a.val := a.property.choose_spec

noncomputable def formElement (a : NormalForm D) : extendedMonoid D :=
  ⟨NormalForm.map D a,⟨a,rfl⟩⟩

theorem extendedForm_formElement (a : NormalForm D) :
    extendedForm D (formElement D a) = a :=
  normalForm_injective D (extendedForm_spec D _)

theorem extendedForm_rightDivides_iff (a b : extendedMonoid D) :
    RightDivides D (extendedForm D a) (extendedForm D b) ↔ ∃ x : extendedMonoid D, b = x*a := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨formElement D x,Subtype.ext ?_⟩
    change b.val = NormalForm.map D x * a.val
    simpa only [extendedForm_spec] using hx
  · rintro ⟨x,hx⟩
    exact ⟨extendedForm D x,by
      simp only [extendedForm_spec]
      exact congrArg Subtype.val hx⟩

noncomputable def extendedGCD (p q : extendedMonoid D) : extendedMonoid D :=
  formElement D (rightGCD_exists D (extendedForm D p) (extendedForm D q)).choose

theorem extendedGCD_spec (p q : extendedMonoid D) :
    IsRightGCD D (extendedForm D p) (extendedForm D q)
      (extendedForm D (extendedGCD D p q)) := by
  rw [extendedGCD,extendedForm_formElement]
  exact (rightGCD_exists D (extendedForm D p) (extendedForm D q)).choose_spec

/-- The enlarged monoid is a full §1 MapSystem, with the new greatest-divisor
operation constructed and verified rather than assumed. -/
noncomputable def extendedSystem : MapSystem (extendedMonoid D) :=
  mapSystemOfSubmonoid (extendedMonoid D) (extendedMonoid_compare D)
    (extendedGCD D)
    (fun p q => by
      have h := extendedGCD_spec D p q
      obtain ⟨a,ha⟩ := (extendedForm_rightDivides_iff D _ _).mp h.1
      obtain ⟨b,hb⟩ := (extendedForm_rightDivides_iff D _ _).mp h.2.1
      exact ⟨a,b,ha,hb⟩)
    (fun p q d hp hq => (extendedForm_rightDivides_iff D _ _).mp
      ((extendedGCD_spec D p q).2.2 _ ((extendedForm_rightDivides_iff D _ _).mpr hp)
        ((extendedForm_rightDivides_iff D _ _).mpr hq)))

noncomputable def oldElement (p : P) : extendedMonoid D :=
  formElement D (formOld D p)

theorem oldElement_val (p : P) : (oldElement D p).val = p.val :=
  normalForm_old D p

theorem oldElement_form (p : P) : extendedForm D (oldElement D p) = formOld D p :=
  extendedForm_formElement D _

theorem extendedGCD_old (p q : P) :
    extendedGCD D (oldElement D p) (oldElement D q) = oldElement D (M.gcd p q) := by
  have hh := extendedGCD_spec D (oldElement D p) (oldElement D q)
  rw [oldElement_form,oldElement_form] at hh
  have hg := rightGCD_old D p q
  have he : extendedForm D (extendedGCD D (oldElement D p) (oldElement D q)) =
      formOld D (M.gcd p q) := rightGCD_unique D hh hg
  apply Subtype.ext
  rw [← extendedForm_spec D (extendedGCD D (oldElement D p) (oldElement D q)),he,
    normalForm_old,oldElement_val]


theorem seed_small {S : Set (Set ℕ)} {A : Set ℕ} (hA : A ∈ S) :
    InIdeal (ReducedFamily M S) A := by
  have h := reducedImage_small M S 1 1 hA
  have h₁ : SetEqFin (M.repr 1 ⁻¹' A) A := by simpa using M.one_repr.preimage A
  have h₂ : SetEqFin (ReducedImage M 1 1 A) A := by
    apply SetEqFin.trans (SetEqFin.image h₁ (M.repr 1))
    simpa using M.one_repr.image A
  exact ideal_almost_mono h h₂.2

theorem new_map_orthogonal (p : extendedMonoid D)
    (hp : (extendedForm D p).1 ≠ []) :
    range p.val.repr ∈ Orthogonal (ReducedFamily M D.seeds) := by
  have h := extendedForm_spec D p
  generalize he : extendedForm D p = a at hp h
  rcases a with ⟨l',r'⟩
  cases l' with
  | nil => exact False.elim (hp rfl)
  | cons b bs =>
    change NormalForm.map D (formCons D b (bs,r')) = p.val at h
    rw [normalForm_cons] at h
    have hh := MapClass.range_mul_almost_left b.map (NormalForm.map D (bs,r'))
    rw [h] at hh
    have ho := Block.range_orthogonal D b
    intro A hA
    exact ((ho A hA).union hh).subset (by
      intro n hn
      by_cases hb : n ∈ range b.map.repr
      · exact Or.inl ⟨hb,hn.2⟩
      · exact Or.inr ⟨hn.1,hb⟩)

theorem new_map_preimage_finite (p : extendedMonoid D)
    (hp : (extendedForm D p).1 ≠ []) {A : Set ℕ} (hA : A ∈ D.seeds) :
    (p.val.repr ⁻¹' A).Finite := by
  have h := orthogonal_generated_iff.mpr (new_map_orthogonal D p hp)
  have hf := h A (seed_small (M := M) hA)
  exact (hf.preimage p.val.strictMono_repr.injective.injOn).subset
    fun n hn => ⟨mem_range_self _,hn⟩

theorem extended_seedIndependent : SeedIndependent (extendedSystem D) D.seeds := by
  intro A hA B hB p q hn
  change (p.val.repr ⁻¹' A ∩ q.val.repr ⁻¹' B).Finite
  by_cases hp : (extendedForm D p).1 = []
  · by_cases hq : (extendedForm D q).1 = []
    · let r := (extendedForm D p).2
      let s := (extendedForm D q).2
      have hp' : p = oldElement D r := by
        apply Subtype.ext
        rw [← extendedForm_spec D p,oldElement_val]
        change (List.map (Block.map D) (extendedForm D p).1).prod * r.val = r.val
        simp [hp]
      have hq' : q = oldElement D s := by
        apply Subtype.ext
        rw [← extendedForm_spec D q,oldElement_val]
        change (List.map (Block.map D) (extendedForm D q).1).prod * s.val = s.val
        simp [hq]
      have hne : A ≠ B ∨ r ≠ s := hn.imp_right (fun h he => h (hp'.trans ((congrArg (oldElement D) he).trans hq'.symm)))
      rw [hp',hq',oldElement_val,oldElement_val,← D.compatible r,← D.compatible s]
      exact D.seedAD A hA B hB r s hne
    · exact (new_map_preimage_finite D q hq hB).subset inter_subset_right
  · exact (new_map_preimage_finite D p hp hA).subset inter_subset_left


theorem oldElement_repr (p : P) :
    (extendedSystem D).repr (oldElement D p) = M.repr p := by
  change (oldElement D p).val.repr = M.repr p
  rw [oldElement_val,D.compatible]

theorem extended_reducedFamily_mono :
    ReducedFamily M D.seeds ⊆ ReducedFamily (extendedSystem D) D.seeds := by
  rintro _ ⟨hi,p,q,A,hA,hr,rfl⟩
  have hR : Reduced (extendedSystem D) (oldElement D p) (oldElement D q) := by
    change extendedGCD D (oldElement D p) (oldElement D q) = 1
    rw [extendedGCD_old,show M.gcd p q = 1 from hr]
    exact Subtype.ext (oldElement_val D 1)
  have he : ReducedImage (extendedSystem D) (oldElement D p) (oldElement D q) A =
      ReducedImage M p q A := by simp only [ReducedImage,oldElement_repr]
  exact ⟨hi,oldElement D p,oldElement D q,A,hA,hR,he.symm⟩

theorem extension_contains_g : D.g ∈ extendedMonoid D := by
  obtain ⟨b,hb⟩ := D.reduce 1 1 D.active_one
  have h := D.factor 1 D.active_one
  change (1 : MapClass)*D.h 1 D.active_one = D.g at h
  have he : NormalForm.map D ([b],1) = D.g := by
    simp only [NormalForm.map,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,Submonoid.coe_one]
    exact hb.symm.trans h
  exact ⟨([b],1),he⟩

theorem extension_g_not_old (p : P) : D.g ≠ p.val := by
  obtain ⟨b,hb⟩ := D.reduce 1 1 D.active_one
  have h := D.factor 1 D.active_one
  change (1 : MapClass)*D.h 1 D.active_one = D.g at h
  intro he
  apply normalForm_old_ne_cons D p b (formOld D 1)
  rw [normalForm_old,normalForm_cons,normalForm_old,Submonoid.coe_one,mul_one,← hb,← he]
  exact h.symm

theorem seedIndependent_insert {S : Set (Set ℕ)} (hS : SeedIndependent M S)
    {Y : Set ℕ} (hY : Y ∈ Orthogonal (ReducedFamily M S))
    (hself : ∀ p q : P, p ≠ q → ((M.repr p ⁻¹' Y) ∩ (M.repr q ⁻¹' Y)).Finite) :
    SeedIndependent M (insert Y S) := by
  have cross (p q : P) (B : Set ℕ) (hB : B ∈ S) :
      ((M.repr p ⁻¹' Y) ∩ (M.repr q ⁻¹' B)).Finite := by
    have h := orthogonal_generated_iff.mpr hY
    have hs := reducedImage_small M S p q hB
    have hf := h (ReducedImage M p q B) hs
    have him := hf.preimage (M.injective p).injOn
    exact him.subset (fun n hn => ⟨hn.1,⟨n,hn.2,rfl⟩⟩)
  intro A hA B hB p q hn
  rcases mem_insert_iff.mp hA with rfl|ha
  · rcases mem_insert_iff.mp hB with rfl|hb
    · exact hself p q (hn.resolve_left (not_not_intro rfl))
    · exact cross p q B hb
  · rcases mem_insert_iff.mp hB with rfl|hb
    · simpa only [inter_comm] using cross q p A ha
    · exact hS A ha B hb p q hn

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
