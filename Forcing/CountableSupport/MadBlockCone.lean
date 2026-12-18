import MadBlockImage

/-! Reading common gap witnesses below one condition of the actual generic. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad.Blocks
variable {w κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

section
variable (M : Structure.{u})

set_predicate Shows_d / shows_m (D V H p a) in M :=
  ⟪∃ t ∈ D, entry_sat_l(p,t,V) ∧ entry_sat_l(a,t,H)⟫

set_predicate Clears_d / clears_m (A D V H L i n r) in M :=
  ⟪∀ q ∈ D, entry_sat_l(q,r,V) → ∀ a ∈ A, Shows_d(D,V,H,q,a) → gap_sat_l(L,i,n,a)⟫

private set_predicate Decide_d / decide_m (D V B p) in M :=
  ⟪p ∈ B ∨ ∀ q ∈ D, entry_sat_l(q,p,V) → ¬ q ∈ B⟫

end

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Ready_d / ready_m (w A D V H p) in M using I :=
  ⟪∀ L, L ⊆ A → finite_sat_l(w,L) → ∀ i ∈ w, ∃ r ∈ D, entry_sat_l(r,p,V) ∧
    ∃ n ∈ w, clears_sat_l(A,D,V,H,L,i,n,r)⟫

variable {U : M.Domain → Prop}

include Z in
/-- If the generic misses a ground set, one generic condition excludes
all its members. The set need not be open. -/
theoremₛ avoids (O : Cond_order_d M D V D) (gen : Generic_d M D V D U)
    (none : ∀ p, U p → ¬ M.mem p B) :
    ∃ p, U p ∧ ∀ q, M.mem q D → Entry_d M q p V → ¬ M.mem q B := by
  let ρ := (((Definable.nilEnv D).push D).push V).push B
  let φ : UnarySchema 3 := {
    code := closedₛ decide_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel p : φ.denote ρ p ↔ Decide_d M D V B p :=
    readₛ decide_sat_l M Z.1 (ρ.push p) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨p,gp,ok⟩ := Mathias.meet Z gen φ ρ (by
    intro r hr
    by_cases hit : ∃ q, M.mem q D ∧ Entry_d M q r V ∧ M.mem q B
    · obtain_dep ⟨q,hq,qr,qb⟩ := hit
      exact ⟨q,hq,qr,(rel q).mpr (.inl qb)⟩
    exact ⟨r,hr,O.refl r hr,(rel r).mpr (.inr (fun q hq qr qb => hit ⟨q,hq,qr,qb⟩))⟩)
  exact ⟨p,gp,((rel p).mp ok).resolve_left (none p gp)⟩

include Z in
theoremₛ clear_at (O : Cond_order_d M D V D) (gen : Generic_d M D V D U) (gp : U p)
    (test : ∀ a, M.mem a A → (∃ t, U t ∧ Entry_d M a t H) → Gap_d M L i n a) :
    ∃ r, M.mem r D ∧ Entry_d M r p V ∧ Clears_d M A D V H L i n r := by
  obtainₛ B,mem := ⟪q ∈ D | ∃ a ∈ A, shows_sat_l(D,V,H,q,a) ∧ ¬ gap_sat_l(L,i,n,a)⟫
  obtain_dep ⟨t,gt,ok⟩ := avoids Z O gen (B := B) (by
    intro q gq qb
    obtain_dep ⟨_,a,ha,⟨s,hs,qs,as'⟩,no⟩ := (mem q).mp qb
    exact no (test a ha ⟨s,gen.upward q s gq hs qs,as'⟩))
  obtain_dep ⟨r,gr,rp,rt⟩ := gen.directed p t gp gt
  have hr := (gen.proper r gr).1
  refine ⟨r,hr,rp,fun q hq qr a ha hit => ?_⟩
  apply Classical.byContradiction
  intro no
  exact ok q hq (O.trans q r t hq hr (gen.proper t gt).1 qr rt)
    ((mem q).mpr ⟨hq,a,ha,hit,no⟩)

local_alias "later" => extension_l M zf D V D U

/-- Find a single cone on which, for every ground finite avoidance
list and every cutoff, conditions deciding a common endpoint are dense.
This is needed because the original name was only read at one generic. -/
theoremₛ cone (O : Cond_order_d M D V D) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {Y : (later).Domain} (bad : Gaps_d (pairing ez) (e w) (e A) Y)
    (table : ∀ a, M.mem a A → (e a ∈ Y ↔ ∃ p, U p ∧ Entry_d M a p H)) :
    ∃ u, U u ∧ ∀ p, M.mem p D → Entry_d M p u V → Ready_d pairs w A D V H p := by
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj all
  obtainₛ B,law := ⟪p ∈ D | ¬ ready_sat_l(w,A,D,V,H,p)⟫ using pairs
  have good p (gp : U p) : Ready_d pairs w A D V H p := by
    rintro L la ⟨k,hk,f,hf⟩ i hi
    obtain_dep ⟨y,hy,test⟩ := bad _ ((subset_iff e inj all).mpr la)
      ⟨e k,mem.mpr hk,e f,image_injection_l e inj all hf⟩ _ (mem.mpr hi)
    obtain ⟨n,hn,rfl⟩ := (all w y).mp hy
    obtain_dep ⟨r,hr,rp,hit⟩ := clear_at Z O gen gp (L := L) (i := i) (n := n)
      (A := A) (H := H) (fun a ha yes => (gap_iff e inj all).mp (test _ ((table a ha).mpr yes)))
    exact ⟨r,hr,rp,n,hn,hit⟩
  obtain_dep ⟨u,gu,yes⟩ := avoids Z O gen (B := B) (fun p gp hp => ((law p).mp hp).2 (good p gp))
  exact ⟨u,gu,fun p hp pu => Classical.byContradiction fun no => yes p hp pu ((law p).mpr ⟨hp,no⟩)⟩

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
