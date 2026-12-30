import Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists

namespace JSP1038.Direct
theorem localData : ∃ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec :=
  (LocalCorrespondence.local_langlands_of_supercuspidal_correspondence
    LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2.2.1
end JSP1038.Direct
#print axioms JSP1038.Direct.localData
