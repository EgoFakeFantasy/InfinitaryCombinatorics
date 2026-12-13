import InfinitaryCombinatorics.PCF.CovPP

/-! A counting lemma for the revised GCH argument. A pointwise
antichain in a product of well-orders can be coded by short histories
of coordinates. This avoids any assumption about partition relations. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I Y : Type u} {a : I → Cardinal.{u}} {μ κ θ : Cardinal.{u}}

theorem power_lt_limit (hm : μ.IsStrongLimit) (hk : κ < μ) (ht : θ < μ) :
    κ ^ θ < μ := by
  calc
    κ ^ θ ≤ (2 ^ κ) ^ θ := power_le_power_right (cantor κ).le
    _ = 2 ^ (κ * θ) := power_mul.symm
    _ < μ := hm.isStrongPrelimit (mul_lt_of_lt hm.aleph0_le hk ht)

theorem history_bound (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hi : #I < μ)
    (f : Y → Section a) (h : ∀ x y, x ≠ y → ∃ i, f y i < f x i) :
    #Y < μ := by
  classical
  cases isEmpty_or_nonempty Y with
  | inl he => simpa using (aleph0_pos.trans hu)
  | inr he =>
    let χ := Order.succ (max ℵ₀ #I)
    have hχ : χ.IsRegular := isRegular_succ (le_max_left _ _)
    have hl : #I < χ := (le_max_right _ _).trans_lt (Order.lt_succ _)
    have hs : χ < μ := hm.isSuccLimit.succ_lt (max_lt hu hi)
    letI := point_nonempty hχ
    let X := Point χ
    let col (x y : Y) : Option I := if he : x ≠ y then some (h x y he).choose else none
    have less (x y : Y) (i : I) (e : col x y = some i) : f y i < f x i := by
      unfold col at e
      split at e
      · rename_i hn
        exact (Option.some.inj e) ▸ (h x y hn).choose_spec
      · contradiction
    let pick (s : Set Y) := if h : s.Nonempty then h.choose else Classical.choice he
    let cand (x : Y) (t : X) (v : ∀ s, s < t → Y) :=
      {y | ∀ s hs, col (v s hs) y = col (v s hs) x}
    let r (x : Y) : X → Y := wellFounded_lt.fix fun t v => pick (cand x t v)
    have eq (x t) : r x t = pick (cand x t (fun s _ => r x s)) := WellFounded.fix_eq _ _ _
    let code (x : Y) (t : X) := col (r x t) x
    have follows (x : Y) (s t : X) (hst : s < t) : col (r x s) (r x t) = code x s := by
      have hn : (cand x t (fun s _ => r x s)).Nonempty := ⟨x,fun _ _ => rfl⟩
      rw [eq x t]
      unfold pick
      rw [dif_pos hn]
      exact hn.choose_spec s hst
    have stop (x : Y) : ∃ t, r x t = x := by
      by_contra! hn
      let c (t : X) := (h (r x t) x (hn t)).choose
      have hc (t) : code x t = some (c t) := dif_pos (hn t)
      -- For each coordinate take a stage with least value among its
      -- occurrences. A subsequent occurrence would strictly decrease it.
      have last (i : I) : ∃ b : X, ∀ t, b < t → c t ≠ i := by
        by_cases hex : ∃ z, c z = i
        · obtain ⟨z,hz⟩ := hex
          let V := {w | ∃ t, c t = i ∧ f (r x t) i = w}
          obtain ⟨_,⟨b,hb,rfl⟩,hv⟩ := wellFounded_lt.has_min V ⟨_,z,hz,rfl⟩
          exact ⟨b,fun t hbt he' => hv _ ⟨t,he',rfl⟩ (less _ _ i
            ((follows x b t hbt).trans ((hc b).trans (congrArg some hb))))⟩
        · exact ⟨Classical.choice (point_nonempty hχ),fun t _ e => hex ⟨t,e⟩⟩
      choose p hp using last
      obtain ⟨t,ht⟩ := strict_bound hχ hl p
      exact hp (c t) t (ht _) rfl
    have inj : Function.Injective code := by
      intro x y heq
      have same (t : X) : r x t = r y t := by
        refine wellFounded_lt.induction (C := fun u => r x u = r y u) t ?_
        intro t ih
        rw [eq x t,eq y t]
        apply congrArg pick
        ext z
        change (∀ s < t, col (r x s) z = code x s) ↔
          (∀ s < t, col (r y s) z = code y s)
        exact ⟨fun h s hs => by rw [← ih s hs,← heq]; exact h s hs,
          fun h s hs => by rw [ih s hs,heq]; exact h s hs⟩
      obtain ⟨t,ht⟩ := stop x
      have e : col (r x t) x = col (r y t) y := congrFun heq t
      rw [← same t,ht] at e
      by_contra hne
      simp [col,hne] at e
    apply (mk_le_of_injective inj).trans_lt
    rw [mk_arrow,lift_id,lift_id,mk_option]
    exact power_lt_limit hm (add_one_lt_of_lt hm.aleph0_le hi) ((mk_ord_toType _).trans_lt hs)

end InfinitaryCombinatorics.PCF
