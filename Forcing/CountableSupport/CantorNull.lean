import CantorSweep

/-! The fair-coin null ideal on the internal Cantor space. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (J : kpair_convention_l.Interpretation M)

/-- On an open set this is the fair-coin bound 2⁻ᵏ, tested on all
clopen subsets. This avoids counting just the eventually zero points of
an open set. -/
set_predicate Light_d / light_m (w P k X) in M using J :=
  ⟪∀ A, clopen_sat_l(w,P,A) → A ⊆ X → tiny_sat_l(w,k,A)⟫

/-- Outer measure zero by arbitrarily small open covers. -/
set_predicate Null_d / null_m (w P X) in M using J :=
  ⟪X ⊆ P ∧ ∀ k ∈ w, ∃ U, open_sat_l(w,P,U) ∧ Light_d(w,P,k,U) ∧ X ⊆ U⟫
end

theoremₛ null_sub (h : Null_d pairs w P X) (sub : M.MemberSubset Y X) :
    Null_d pairs w P Y := by
  refine ⟨fun x e => h.1 x (sub x e),?_⟩
  intro k hk
  obtain_dep ⟨U,op,sm,xu⟩ := h.2 k hk
  exact ⟨U,op,sm,fun x e => xu x (sub x e)⟩

theoremₛ light (P : M.Domain) (h : Tiny_d pairs w k X) : Light_d pairs w P k X :=
  fun _ _ sub => soften Z h (fun _ e => e) sub

/-- A cylinder fixing any block of k bits has cost at most 2⁻ᵏ. -/
theoremₛ tube_bits (hw : M.IsOmega w) (power : pow P w)
    (hm : M.mem m w) (sub : M.MemberSubset D m)
    (size : card k D) (t : Tube_d M P D x C) : Tiny_d pairs w k C := by
  obtainₛ E,e := ⟪𝒫(k)⟫
  obtainₛ F,f := ⟪𝒫(D)⟫
  obtainₛ U,u := ⟪𝒫(m)⟫
  obtain_dep ⟨A,a⟩ := words Z m C
  have dec : Decided_d M P C m := by
    intro y hy z hz yz
    exact (t z).mpr ⟨hz,link ((t y).mp hy).2 (trim sub yz)⟩
  obtainₛ W,fa := ⟪F × A⟫ using pairs
  obtain_dep ⟨g,hg⟩ := size
  have cap : Upper_d pairs F A U := by
    refine ⟨W,fa,reset_bits Z fa (fun i hi => (f i).mp hi) ?_ ?_⟩
    · intro y z hy hz
      exact link (flip ((t y).mp ((a y).mp hy).1).2) ((t z).mp ((a z).mp hz).1).2
    intro i y z hi hy h
    exact (u z).mpr (patch_sub h (fun j hj => sub j ((f i).mp hi j hj)) ((a y).mp hy).2)
  exact ⟨E,e,start Z hw power hm dec u a (weaker Z cap
    (ZF.power_injection_l pairs zf e f hg) (refl Z A))⟩

theoremₛ singleton (hw : M.IsOmega w) (power : pow P w) (hx : M.mem x P)
    (sub : ∀ y, M.mem y X → y = x) : Null_d pairs w P X := by
  refine ⟨fun y h => (sub y h).symm ▸ hx,?_⟩
  intro k hk
  obtain_dep ⟨C,c⟩ := tube Z P k x
  refine ⟨C,open_of_clopen (clopen_tube hk c),
    light Z P (tube_bits Z hw power hk (fun _ h => h) (refl Z k) c),?_⟩
  intro y hy
  have eq := sub y hy
  subst y
  exact (c x).mpr ⟨hx,agree_self k x⟩

/-- No positive precision k allows the whole cube as a cover. -/
theoremₛ full_large (hw : M.IsOmega w) (power : pow P w) (nz : M.mem i k) :
    ¬ Tiny_d pairs w k P := by
  rintro ⟨D,d,n,hn,after⟩
  obtainₛ U,u := ⟪𝒫(n)⟫
  obtain_dep ⟨W,du,le⟩ := after n hn (fun _ h => h) U U u
    (cube power ((hw.isOrdinal kp).transitive.memberSubset hn) u)
  obtain_dep ⟨e,empty,_⟩ := hw.1.1
  have ed := (d e).mpr (fun x h => (empty x h).elim)
  have kd := (d k).mpr (fun _ h => h)
  obtain_dep ⟨H,seen,sep,tag⟩ := tags Z du
  obtainₛ A,part := ⟪v ∈ W | entry_sat_l(e,v,H)⟫
  have wf : fin W := by
    obtain_dep ⟨m,hm,um⟩ := small_words Z hw hn u
    exact ⟨m,hm,trans Z le um⟩
  have all := exhaust Z hw wf (fun v hv => ((part v).mp hv).1)
    (trans Z le (tag e ed A part).1)
  obtain_dep ⟨v,p⟩ := (pairs).total k n
  have vw := (du v).mpr ⟨k,kd,n,(u n).mpr (fun _ h => h),p⟩
  exact empty i (sep k e v (seen v k n vw p) ((part v).mp (all v vw)).2 ▸ nz)

theoremₛ proper (hw : M.IsOmega w) (power : pow P w) : ¬ Null_d pairs w P P := by
  intro h
  obtain_dep ⟨e,_,he⟩ := hw.1.1
  obtain_dep ⟨k,s,hk⟩ := hw.1.2 e he
  obtain_dep ⟨U,_,small,sub⟩ := h.2 k hk
  exact full_large Z hw power s.predecessor_mem (small P (full hw P) sub)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
