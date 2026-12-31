import Formalizations.CHBracket.ContinuumSize
import Formalizations.CHBracket.ReverseCH

/-!
# Monochromatic sets for every nonempty finite palette under CH

An internal colouring is required to have unique labels only inside its
declared palette. Before applying Erdős–Rado with ω colours we discard
all other labels by separation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

variable {M : Structure.{1}} (z : M.Models ZFC)

theorem finite_homogeneous {w k c d a R : M.Domain} (hw : M.IsOmega w)
    (hk : FirstUncountable_d (canonical (ZFC.models_zf_l z)) w k)
    (hc : NextCard_d (canonical (ZFC.models_zf_l z)) k c)
    (h : CH_d (canonical (ZFC.models_zf_l z))) (sub : M.MemberSubset d w)
    (ha : M.mem a d) (paint : Paint_d (canonical (ZFC.models_zf_l z)) d c R) :
    ∃ A, M.MemberSubset A c ∧ M.Equinumerous (canonical (ZFC.models_zf_l z)) k A ∧
      ∃ m, M.mem m d ∧ ∀ x, M.mem x A → ∀ y, M.mem y A → x ≠ y →
        Edge_d (canonical (ZFC.models_zf_l z)) R x y m := by
  have zf := ZFC.models_zf_l z
  let I := canonical zf
  obtain ⟨S,s⟩ := compression zf R d w c a
  have read x (hx : M.mem x c) y (hy : M.mem y c) n (hn : M.mem n w) :
      Edge_d I S x y n ↔ M.mem n d ∧ Edge_d I R x y n := by
    rw [s _ hx _ hy _ hn]
    constructor
    · rintro ⟨m,hm,e,⟨_,rfl⟩|⟨no,_⟩⟩
      · exact ⟨hm,e⟩
      exact (no (sub _ hm)).elim
    exact fun t => ⟨n,t.1,t.2,.inl ⟨hn,rfl⟩⟩
  have p : Paint_d I w c S := by
    intro x hx y hy
    obtain ⟨⟨m,hm,e⟩,symm,uniq⟩ := paint x hx y hy
    refine ⟨⟨m,sub _ hm,(read _ hx _ hy _ (sub _ hm)).mpr ⟨hm,e⟩⟩,?_,?_⟩
    · intro n hn f
      obtain ⟨t,g⟩ := (read _ hx _ hy _ hn).mp f
      exact (read _ hy _ hx _ hn).mpr ⟨t,symm n t g⟩
    intro n hn l hl f g
    obtain ⟨nt,f'⟩ := (read _ hx _ hy _ hn).mp f
    obtain ⟨lt,g'⟩ := (read _ hx _ hy _ hl).mp g
    exact uniq _ nt _ lt f' g'
  obtain ⟨A,sa,eq,m,hm,hom⟩ := ch_homogeneous I z hw hk hc h p
  have inside x hx y hy ne := (read _ (sa x hx) _ (sa y hy) _ hm).mp (hom _ hx _ hy ne)
  refine ⟨A,sa,eq,?_⟩
  by_cases t : M.mem m d
  · exact ⟨m,t,fun x hx y hy ne => (inside x hx y hy ne).2⟩
  exact ⟨a,ha,fun x hx y hy ne => (t (inside x hx y hy ne).1).elim⟩

theorem ch_finite (h : CH_d (canonical (ZFC.models_zf_l z))) :
    FiniteTheorem_d (canonical (ZFC.models_zf_l z)) := by
  have zf := ZFC.models_zf_l z
  obtain ⟨w,k,c,hw,hk,hc⟩ := cardinals (canonical zf) zf
  refine ⟨w,k,c,hw,hk,hc,?_⟩
  rintro d hd ⟨a,ha⟩ R p
  obtain ⟨A,sa,eq,m,hm,hom⟩ := finite_homogeneous z hw hk hc h
    ((hw.isOrdinal (ZF.modelsKP zf)).transitive d hd) ha p
  exact ⟨A,sa,eq,m,hm,m,hm,fun x hx y hy ne => .inl (hom x hx y hy ne)⟩

theorem ch_imp_finite : Derives ZFC (implies ch twoColors) := by
  apply LargeModels.complete (.zf .extensionality)
  intro N n
  let t := N.nonempty.some
  have m := ZFC.models_zf_l n
  rw [implication_at,at_env ch t,at_env twoColors t]
  exact fun p => (finiteTheorem_sat_l (canonical m) m.1 _).mpr
    (ch_finite n ((ch_sat_l (canonical m) m.1 _).mp p))

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
