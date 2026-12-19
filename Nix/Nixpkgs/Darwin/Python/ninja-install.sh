runHook preInstall

install -Dm555 -t $out/bin ninja
installShellCompletion --name ninja \
  --bash misc/bash-completion \
  --zsh misc/zsh-completion

runHook postInstall
