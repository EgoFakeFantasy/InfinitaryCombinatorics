import InfinitaryCombinatorics.MAD.OrbitPoint

/-!
# Signed, reduced words acting at infinity

Words are printed in composition order: the leftmost letter acts last.
A negative letter is a partial inverse, never an arbitrarily totalized inverse.
The empty word supplies the identity; it is not a free generator.
-/

namespace InfinitaryCombinatorics.MADTheory.Orbit
open Set Filter

noncomputable section

abbrev Letter := Shift × Bool
abbrev Word := List Letter

def bar (l : Letter) : Letter := (l.1,!l.2)

@[simp] theorem bar_bar (l : Letter) : bar (bar l) = l := by simp [bar]

def dual (w : Word) : Word := w.reverse.map bar

@[simp] theorem dual_nil : dual [] = [] := rfl
@[simp] theorem dual_cons (l : Letter) (w : Word) :
    dual (l :: w) = dual w ++ [bar l] := by simp [dual]

@[simp] theorem dual_dual (w : Word) : dual (dual w) = w := by
  simp [dual, List.map_reverse, Function.comp_def]

def Red (w : Word) : Prop := w.IsChain (fun a b => a ≠ bar b)
def Over (S : Set Shift) (w : Word) : Prop := ∀ l ∈ w, l.1 ∈ S

variable {S T : Set Shift} {u v w : Word} {l k : Letter} {p q r : Point}

@[simp] theorem red_nil : Red [] := List.isChain_nil
@[simp] theorem red_singleton : Red [l] := List.isChain_singleton _
theorem Red.tail (h : Red (l :: w)) : Red w := (List.isChain_cons.mp h).2
theorem Red.left (h : Red (u ++ v)) : Red u := (List.isChain_append.mp h).1
theorem Red.right (h : Red (u ++ v)) : Red v := (List.isChain_append.mp h).2.1
theorem Red.next (h : Red (l :: k :: w)) : l ≠ bar k := (List.isChain_cons_cons.mp h).1
theorem Red.rev (h : Red w) : Red (dual w) := by
  unfold dual Red
  rw [List.isChain_map,List.isChain_reverse]
  simp only [bar_bar]
  have e : (fun a b : Letter => bar b ≠ a) = (fun a b : Letter => a ≠ bar b) := by
    funext a b
    exact propext ne_comm
  rw [e]; exact h

theorem Red.join (hu : Red (l :: u)) (hv : Red (k :: v)) (hne : l ≠ k) :
    Red (dual (l :: u) ++ (k :: v)) := by
  refine List.isChain_append.mpr ⟨hu.rev,hv,?_⟩
  simp only [dual, List.getLast?_map, List.getLast?_reverse, List.head?_cons,
    Option.map_some, Option.mem_def, Option.some.injEq]
  rintro _ rfl _ rfl e
  exact hne (by simpa using congrArg bar e)

@[simp] theorem over_nil : Over S [] := by simp [Over]
@[simp] theorem over_cons : Over S (l :: w) ↔ l.1 ∈ S ∧ Over S w := by simp [Over]
@[simp] theorem over_append : Over S (u ++ v) ↔ Over S u ∧ Over S v := by
  simp [Over, or_imp, forall_and]
theorem Over.mono (h : Over S w) (hST : S ⊆ T) : Over T w :=
  fun l hl => hST (h l hl)
theorem Over.rev (h : Over S w) : Over S (dual w) := by
  intro l hl
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  exact h k (List.mem_reverse.mp hk)

def Edge (l : Letter) (p q : Point) : Prop :=
  if l.2 then act l.1 p = q else act l.1 q = p

def Path : Word → Point → Point → Prop
  | [], p, q => p = q
  | l :: w, p, q => ∃ r, Path w p r ∧ Edge l r q

theorem Edge.rev (h : Edge l p q) : Edge (bar l) q p := by
  cases l with
  | mk f b => cases b <;> simpa [bar, Edge] using h

theorem Edge.cancel (h : Edge l p r) (h' : Edge l q r) : p = q := by
  by_cases e : l.2 = true
  · rw [Edge, if_pos e] at h h'
    exact act_injective _ (h.trans h'.symm)
  · rw [Edge, if_neg e] at h h'
    exact h.symm.trans h'

theorem path_append : Path (u ++ v) p q ↔ ∃ r, Path v p r ∧ Path u r q := by
  induction u generalizing q with
  | nil => simp [Path]
  | cons l u ih =>
    simp only [List.cons_append, Path, ih]
    constructor
    · rintro ⟨x,⟨y,hy,hx⟩,hxq⟩
      exact ⟨y,hy,x,hx,hxq⟩
    · rintro ⟨y,hy,x,hx,hxq⟩
      exact ⟨x,⟨y,hy,hx⟩,hxq⟩

theorem Path.rev (h : Path w p q) : Path (dual w) q p := by
  induction w generalizing q with
  | nil => exact Eq.symm h
  | cons l w ih =>
    obtain ⟨r,hr,he⟩ := h
    rw [dual_cons,path_append]
    exact ⟨r,⟨q,rfl,he.rev⟩,ih hr⟩

def step (l : Letter) (s : Set ℕ) := if l.2 then l.1 '' s else l.1 ⁻¹' s

def orbit : Word → Set ℕ → Set ℕ
  | [], s => s
  | l :: w, s => step l (orbit w s)

variable {s : Set ℕ}

theorem on_step : On q (step l s) ↔ ∃ p, On p s ∧ Edge l p q := by
  rcases l with ⟨f,_|_⟩
  · simp [step,Edge,on_preimage]
  · exact on_image f

theorem on_orbit : On q (orbit w s) ↔ ∃ p, On p s ∧ Path w p q := by
  induction w generalizing q with
  | nil => simp [orbit,Path]
  | cons l w ih =>
    simp only [orbit,on_step,ih,Path]
    constructor
    · rintro ⟨r,⟨p,hp,hpr⟩,hr⟩
      exact ⟨p,hp,r,hpr,hr⟩
    · rintro ⟨p,hp,r,hpr,hr⟩
      exact ⟨r,⟨p,hp,hpr⟩,hr⟩

/-- The concrete graph relations. -/
def Move (l : Letter) (i j : ℕ) : Prop := if l.2 then l.1 i = j else l.1 j = i

def Walk : Word → ℕ → ℕ → Prop
  | [], i, j => i = j
  | l :: w, i, j => ∃ k, Walk w i k ∧ Move l k j

theorem edge_iff (x y : Ray) : Edge l (pt x) (pt y) ↔
    ∀ᶠ n in cofinite, Move l (x.1 n) (y.1 n) := by
  have e (f : Shift) (a b : Ray) :
      act f (pt a) = pt b ↔ f ∘ a.1 =ᶠ[cofinite] b.1 := by
    unfold act
    rw [pt_eq]
    have ha := (rep_pt a).fun_comp f
    exact ⟨fun h => ha.symm.trans h, fun h => ha.trans h⟩
  rcases l with ⟨f,_|_⟩
  · exact e f y x
  · exact e f x y

private theorem relay {P : ℕ → ℕ → Prop} (h : ∀ᶠ n in cofinite, ∃ k, P n k) :
    ∃ u : ℕ → ℕ, ∀ᶠ n in cofinite, P n (u n) := by
  have aux (n : ℕ) : ∃ k, (∃ i, P n i) → P n k := by
    by_cases hi : ∃ i, P n i
    · exact ⟨hi.choose,fun _ => hi.choose_spec⟩
    · exact ⟨0,fun k => (hi k).elim⟩
  choose u hu using aux
  exact ⟨u,h.mono hu⟩

private theorem back_escapes {u : ℕ → ℕ} {y : Ray}
    (h : ∀ᶠ n in cofinite, Move l (u n) (y.1 n)) : Tendsto u cofinite cofinite := by
  rcases l with ⟨f,_|_⟩
  · exact (f.injective.tendsto_cofinite.comp y.2).congr' h
  · exact escapes (f := f) (y.2.congr' (EventuallyEq.symm h))

theorem path_iff (x y : Ray) : Path w (pt x) (pt y) ↔
    ∀ᶠ n in cofinite, Walk w (x.1 n) (y.1 n) := by
  induction w generalizing y with
  | nil => exact pt_eq
  | cons l w ih =>
    constructor
    · rintro ⟨r,h,k⟩
      rw [← pt_rep r] at h k
      exact ((ih _).mp h |>.and ((edge_iff _ _).mp k)).mono
        (fun n hn => ⟨(rep r).1 n,hn⟩)
    · intro h
      obtain ⟨u,hu⟩ := relay (P := fun n k => Walk w (x.1 n) k ∧ Move l k (y.1 n)) h
      obtain ⟨hw,he⟩ := eventually_and.mp hu
      let z : Ray := ⟨u,back_escapes (y := y) he⟩
      exact ⟨pt z,(ih z).mpr hw,(edge_iff z y).mpr he⟩

private theorem walk_escapes {x : Ray} {v : ℕ → ℕ}
    (h : ∀ᶠ n in cofinite, Walk w (x.1 n) (v n)) : Tendsto v cofinite cofinite := by
  induction w generalizing v with
  | nil => exact x.2.congr' h
  | cons l w ih =>
    obtain ⟨u,hu⟩ := relay (P := fun n k => Walk w (x.1 n) k ∧ Move l k (v n)) h
    obtain ⟨hw,he⟩ := eventually_and.mp hu
    rcases l with ⟨f,_|_⟩
    · exact escapes (f := f) ((ih hw).congr' (EventuallyEq.symm he))
    · exact (f.injective.tendsto_cofinite.comp (ih hw)).congr' he

theorem agreement_iff :
    {i | ∃ j, Walk u i j ∧ Walk v i j}.Infinite ↔
      ∃ p q, Path u p q ∧ Path v p q := by
  rw [exists_on]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨y,hy⟩ := relay
      (P := fun n j => Walk u ((rep p).1 n) j ∧ Walk v ((rep p).1 n) j) h
    obtain ⟨hu,hv⟩ := eventually_and.mp hy
    let z : Ray := ⟨y,walk_escapes (x := rep p) hu⟩
    exact ⟨pt (rep p),pt z,(path_iff _ _).mpr hu,(path_iff _ _).mpr hv⟩
  · rintro ⟨p,q,hu,hv⟩
    rw [← pt_rep p,← pt_rep q] at hu hv
    exact ⟨p,((path_iff _ _).mp hu |>.and ((path_iff _ _).mp hv)).mono
      (fun n hn => ⟨(rep q).1 n,hn⟩)⟩

end
end InfinitaryCombinatorics.MADTheory.Orbit
