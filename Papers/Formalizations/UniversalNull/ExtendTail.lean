import Formalizations.UniversalNull.HalfTransport
import Formalizations.UniversalNull.DiagonalTree
import Formalizations.UniversalNull.Branch

/-! To compare two new points that agree off n, truncate both at the
same old level. This preserves agreement on every bit outside n. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable {A₀ B₀ A₁ B₁ R₀ R₁ U₀ U₁ V₀ V₁ X₀ X₁ Y₀ Y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
variable {P' g' U' : N₀.Domain} (nat : N₀.IsOmega (ι w)) (power : N₀.IsPowerSetOf P' (ι w))
include Z Z' inj all hw py nat

theoremₛ truncated_point (x : N₀.Domain) (hl : M.mem l w) :
    ∃ a, M.mem a P ∧ M.MemberSubset a l ∧ Agree_d N₀ (ι l) (ι a) x := by
  obtain_dep ⟨v,_,ag⟩ := old_prefix Z Z' ι inj all hw nat py x hl
  obtain_dep ⟨a,_,al,_,_,patch⟩ := decompose Z l v
  exact ⟨a,(py a).mpr (fun i h => (hw.isOrdinal kp).transitive l hl i (al i h)),al,
    link ((old_agree ι inj all).mpr (patch_on patch)) ag⟩

include power in
theoremₛ extend_tail_map (cu : Clopen_d M w P U) (fg : fn g P P)
    (uniform : RandomInput.Uniform_d M w g) (locality : TailMap_d M w U g)
    (ext : Extends_d N₀ (ι w) P' (ι g) g') (exp : Expand_d N₀ (ι w) P' (ι U) U') :
    TailMap_d N₀ (ι w) U' g' := by
  have dense := ((checked_law Z Z' ι inj all hw py).2 P' power).1
  have old : N₀.IsSetFunctionFromTo (pairing Z') (ι g) (ι P) (ι P) := image_function_l ι inj all fg
  obtain_dep ⟨d,hd,dec⟩ := cu.2
  intro n' hn'
  obtain_dep ⟨n,hn,rfl⟩ := (all w n').mp hn'
  obtain_dep ⟨m,hm,act⟩ := locality n hn
  refine ⟨ι m,(mem).mpr hm,?_⟩
  intro x hx y hy tail a b xa yb i off
  by_cases hi : N₀.mem i (ι w)
  · obtain_dep ⟨j,hj,rfl⟩ := (all w i).mp hi
    obtain_dep ⟨r,sr,hr⟩ := hw.1.2 j hj
    obtain_dep ⟨k₀,hk₀,mod⟩ := check_uniform Z Z' ι inj all uniform (ι r) ((mem).mpr hr)
    obtain_dep ⟨k,hk,rfl⟩ := (all w k₀).mp hk₀
    obtain_dep ⟨l,hl,dl,kl⟩ := join_nat Z hw hd hk
    have law := limit_modulus ((mem).mpr hk) ((mem).mpr hr)
      mod ext
    have approx (x a) (hx : N₀.mem x U') (xa : Entry_d N₀ x a g') :
        ∃ u v, M.mem u U ∧ M.MemberSubset u l ∧ Agree_d N₀ (ι l) (ι u) x ∧ ent u v g ∧
          (N₀.mem (ι j) a ↔ M.mem j v) := by
      obtain_dep ⟨u,hu,ul,ag⟩ := truncated_point Z hw py Z' ι inj all nat x hl
      obtain_dep ⟨z,hz,xz⟩ := ((exp x).mp hx).2 (ι d) ((mem).mpr hd)
      obtain_dep ⟨v,hv,rfl⟩ := (all U z).mp hz
      have uu := dec v hv u hu ((old_agree ι inj all).mp
        (link (flip xz) (flip (trim ((subset_iff ι inj all).mpr dl) ag))))
      obtain_dep ⟨s,_,us⟩ := fg.2.2 u hu
      have us' := extends_entry Z' dense old ext ((edge _ _ _).mp us)
      have same := law x a (ι u) (ι s) xa us' (flip (trim ((subset_iff ι inj all).mpr kl) ag))
      exact ⟨u,s,uu,ul,ag,us,(same _ ((mem).mpr sr.predecessor_mem)).trans mem⟩
    obtain_dep ⟨u,v,hu,ul,ux,uv,ja⟩ := approx x a hx xa
    obtain_dep ⟨p,q,hp,pl,py₀,pq,jb⟩ := approx y b hy yb
    have eq : TailEq_d M n u p := by
      intro t nt
      by_cases tl : M.mem t l
      · have tl' := (mem).mpr tl
        exact (image_member_l ι inj all).symm.trans ((ux _ tl').trans
          ((tail _ (fun e => nt ((mem).mp e))).trans ((py₀ _ tl').symm.trans (image_member_l ι inj all))))
      exact iff_of_false (fun h => tl (ul t h)) (fun h => tl (pl t h))
    exact ja.trans ((act u hu p hp eq v q uv pq j (fun e => off ((mem).mpr e))).trans jb.symm)
  exact iff_of_false (fun h => hi ((power a).mp ((ext x a).mp xa).2.1 i h))
    (fun h => hi ((power b).mp ((ext y b).mp yb).2.1 i h))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
